"""解決法の丸テーブル v0（ルミ・2026-12-12）

所長指示書「解決法の丸テーブル」をコード化したもの。円卓の一席に一つの武器（解決法）が座る。
席数に上限なし。新しい武器は Weapon を作って SEATS に足すだけ。

運用の条件（所長 2026-12-12）：
  まずこの作りで動かす。足りないとわかったら、そのとき追加する。
  （例：解なしの証明書の外部検証、3つ以上の組み合わせ、SAT以外の問題の変換席）

役割分担：
  コード＝武器を回す・向きつきの相性表を埋める・止まったときの診断・短い報告
  AI（ルミ・みらい・他の研究員）＝報告を読んで新しい武器の案を出す（判断の席はコードにしない）

判定の区別（指示書の【判定の約束】）：
  「この武器では解けなかった」 ＝ 単独実行の 'none' / 'partial'
  「今の円卓では未解決」       ＝ 構造の席の往復で固定点に達して止まった
  「解が存在しないことを証明」  ＝ 'UNSAT' かつ ラベルが「証明」のもの
ラベル：
  証明（解を元の式で検証）       … SAT。見つけた解を元の式に代入して全節を確認済み
  証明（健全な推論・死因つき）   … 単位伝播の矛盾／GF(2)の 0=1／鳩の巣（Hall）。推論は健全。実装の形式検証はしていない
  実測（ソルバー判定・証明書未検証）… CaDiCaL のUNSAT。証明書の外部検証器は未導入
"""
import time
from collections import defaultdict
try:
    from pysat.solvers import Solver
except ImportError:                 # 部品なし版：CDCLの席は休み、構造の席は動く
    Solver = None

from .core import Cost, satisfies, nvars
from .easy import simplify
from .methods import peel
from .roundtable import unit_channel, parity_channel, counting_channel

PROOF_SAT = "証明（解を元の式で検証）"
PROOF_RULE = "証明（健全な推論・死因つき）"
MEASURED_SOLVER = "実測（ソルバー判定・証明書未検証）"


# ---------------------------------------------------------------- 状態
class State:
    """席から席へ渡すもの：いまの式 F と、確定した値 assign（変数→bool）。
    F は元の式と充足可能性が同じであること（変換の席はこれを守る）。"""
    def __init__(self, F, assign=None, n=None, note=None, F0=None):
        self.F = [frozenset(c) for c in F]
        self.F0 = self.F if F0 is None else F0      # 元の式（解の検証は必ずこれで行う）
        self.assign = dict(assign or {})
        self.n = n or nvars(self.F0)
        self.note = list(note or [])

    def copy(self):
        return State(self.F, self.assign, self.n, self.note, self.F0)

    def residual(self):
        return simplify(self.F, self.assign)


class Result:
    """status ∈ SAT / UNSAT / partial（何か確定した）/ none（何も言えない）"""
    def __init__(self, status, state, why="", label="", fixed=0, seconds=0.0, conflicts=None):
        self.status, self.state, self.why, self.label = status, state, why, label
        self.fixed, self.seconds, self.conflicts = fixed, seconds, conflicts

    @property
    def solved(self):
        return self.status in ("SAT", "UNSAT")

    def short(self):
        if self.status == "partial" and self.fixed == 0:
            return f"書き換え（{self.why}）"
        return {"SAT": "解あり", "UNSAT": "解なし", "partial": f"途中（{self.fixed}個確定）", "none": "何も言えない"}[self.status]


# ---------------------------------------------------------------- 武器（席）
class Weapon:
    """指示書の登録項目そのまま。kind:
       channel   … 確定値を足す／矛盾を出す（式は変えない）
       transform … 式を充足可能性を保ったまま書き換える（前処理）
       solver    … 最後まで判定する"""
    def __init__(self, wid, name, source, condition, takes, returns, kind, run, applies=None):
        self.wid, self.name, self.source = wid, name, source
        self.condition, self.takes, self.returns, self.kind = condition, takes, returns, kind
        self._run = run
        self.applies = applies or (lambda st: True)
        self.good, self.stuck = [], []          # 得意な例・止まった例（実行で自動記録）

    def __call__(self, st):
        return self._run(st)


def _channel_runner(ch):
    """チャネル単独を固定点まで回す。"""
    def run(st):
        st = st.copy(); cost = Cost(); t0 = time.perf_counter(); before = len(st.assign)
        while True:
            status, info = ch(st.F, st.assign, cost)
            if status == "UNSAT":
                return Result("UNSAT", st, info, PROOF_RULE, len(st.assign) - before, time.perf_counter() - t0)
            if status == "implied" and info:
                st.assign.update(info); continue
            break
        return _finish(st, before, t0)
    return run


def verify_sat(st, partial):
    """解を元の式で検証する。変換の席が消した変数は、元の式から値を復元してから検証。
    返り: (検証済みの全割当 or None, 注記)"""
    full = {v: partial.get(v, False) for v in range(1, st.n + 1)}
    if satisfies(st.F0, full):
        return full, ""
    if Solver is None:
        return None, "消された変数の復元には python-sat が要る（部品なし版では検証できず）"
    live = {abs(l) for c in st.F for l in c} | set(st.assign)
    assum = [v if partial.get(v, False) else -v for v in live if v in partial]
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in st.F0]) as s:
        if s.solve(assumptions=assum):
            m = {abs(l): l > 0 for l in s.get_model()}
            full = {v: m.get(v, False) for v in range(1, st.n + 1)}
            if satisfies(st.F0, full):
                return full, "消された変数の値は元の式から復元"
    return None, "元の式で検証できず（要調査）"


def _finish(st, before, t0):
    G = st.residual()
    fixed = len(st.assign) - before
    if frozenset() in G:
        return Result("UNSAT", st, "空節", PROOF_RULE, fixed, time.perf_counter() - t0)
    if not G:
        full, note = verify_sat(st, st.assign)
        if full is not None:
            st.assign = full
            return Result("SAT", st, "全節を満たした" + (f"（{note}）" if note else ""), PROOF_SAT, fixed, time.perf_counter() - t0)
    return Result("partial" if fixed else "none", st, "", "", fixed, time.perf_counter() - t0)


def _cdcl(st):
    t0 = time.perf_counter()
    if Solver is None:
        return Result("none", st, "CDCLは休み（python-sat が入っていない）", "", 0, 0.0, None)
    G = st.residual()
    if frozenset() in G:
        return Result("UNSAT", st, "空節", PROOF_RULE, 0, time.perf_counter() - t0, 0)
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in G]) as s:
        r = s.solve(); conf = s.accum_stats().get("conflicts", 0)
        if not r:
            return Result("UNSAT", st, "CaDiCaLが解なしと判定", MEASURED_SOLVER, 0, time.perf_counter() - t0, conf)
        model = {abs(l): l > 0 for l in s.get_model()}
    st = st.copy()
    full, note = verify_sat(st, {**model, **st.assign})
    if full is not None:
        st.assign = full
        return Result("SAT", st, "CaDiCaLの解" + (f"（{note}）" if note else ""), PROOF_SAT, 0, time.perf_counter() - t0, conf)
    return Result("none", st, "解の検証に失敗（要調査）", "", 0, time.perf_counter() - t0, conf)


def _peel(st):
    t0 = time.perf_counter(); st = st.copy()
    G = st.residual(); before = len(G)
    H = peel(set(G), Cost())
    st.F = [frozenset(c) for c in H]   # 残余を置き換える。確定値はそのまま持ち歩く
    st.note.append(f"peel {before}→{len(H)}節")
    r = _finish(st, len(st.assign), t0)
    r.why = f"節 {before}→{len(H)}"
    if not r.solved and len(H) != before:
        r.status = "partial"           # 表現を書き換えた（確定値は増えていない）
    return r


def dp_eliminate(F, max_gen=2, budget=10000):
    """変数消去（Davis–Putnam）：消しても節が増えにくい変数から消す。充足可能性は保つ。"""
    F = [set(c) for c in F]; elim = 0
    while elim < budget:
        pos, neg = defaultdict(list), defaultdict(list)
        for i, c in enumerate(F):
            for l in c:
                (pos if l > 0 else neg)[abs(l)].append(i)
        cand, best = None, None
        for v in set(pos) | set(neg):
            p, q = len(pos.get(v, [])), len(neg.get(v, []))
            if p == 0 or q == 0 or p * q > max_gen:
                continue
            if best is None or p * q < best:
                best, cand = p * q, v
        if cand is None:
            break
        v = cand
        new = []
        for a in (F[i] for i in pos[v]):
            for b in (F[i] for i in neg[v]):
                r = (a - {v}) | (b - {-v})
                if not any(-l in r for l in r):
                    new.append(r)
        idx = set(pos[v]) | set(neg[v])
        F = [c for i, c in enumerate(F) if i not in idx] + new
        seen, G = set(), []
        for c in F:
            fc = frozenset(c)
            if fc not in seen:
                seen.add(fc); G.append(set(c))
        F = G; elim += 1
    return [frozenset(c) for c in F], elim


def _dp(st):
    t0 = time.perf_counter(); st = st.copy()
    G = st.residual(); before = len(G)
    H, k = dp_eliminate(G)
    st.F = H                           # 確定値はそのまま持ち歩く
    st.note.append(f"変数消去 {k}個")
    r = _finish(st, len(st.assign), t0)
    r.why = f"{k}変数を消去・節 {before}→{len(H)}" + (f"／{r.why}" if r.solved else "")
    if not r.solved and k > 0:
        r.status = "partial"
    return r


SEATS = [
    Weapon("W01", "単位伝播", "Davis–Putnam–Logemann–Loveland（1962）の基本操作",
           "節の形の式なら常に使える", "式＋確定値", "新しい確定値／矛盾",
           "channel", _channel_runner(unit_channel)),
    Weapon("W02", "偶奇の掃き出し（GF(2)）", "ガウス消去。Tseitin式の弱点として既知。研究所版は2026-12-10に全幅対応",
           "偶奇（XOR）の形が節の中に完全な形で入っているとき", "式＋確定値", "偶奇から強制される確定値／0=1の矛盾",
           "channel", _channel_runner(parity_channel)),
    Weapon("W03", "鳩の巣の数え上げ（Hall）", "Hallの結婚定理（1935）。鳩の巣は解消法では指数的（Haken 1985）",
           "「どこかに入る」と「同じ所に2つ入れない」の形が読めるとき", "式＋確定値", "数が合わない矛盾（確定値は出さない）",
           "channel", _channel_runner(counting_channel)),
    Weapon("W04", "CDCL（CaDiCaL）", "矛盾から学ぶ探索。現在の標準的なSATソルバー",
           "いつでも使える（ただし構造によっては指数的に遅い）", "式＋確定値", "解あり（解つき）／解なし",
           "solver", _cdcl),
    Weapon("W05", "変数消去（DP）", "Davis–Putnam（1960）の存在量化消去。現代ソルバーの前処理でも使われる",
           "消しても節が増えない変数があるとき", "式＋確定値", "変数が減った同値な式",
           "transform", _dp),
    Weapon("W06", "畳み込み（peel）", "解消法の一歩：(C∨v)(C∨¬v)→C を繰り返す",
           "同じ残りを持つ正負の節の対があるとき", "式＋確定値", "節が減った同値な式",
           "transform", _peel),
]

STRUCT = ["W01", "W02", "W03"]   # 探索なしの構造の席（往復させる組）


def seat(wid):
    return next(w for w in SEATS if w.wid == wid)


# ---------------------------------------------------------------- 実行
def run_seq(st, wids):
    """席を順に回す。途中で解けたら止める。"""
    trail = []
    for wid in wids:
        r = seat(wid)(st)
        trail.append((wid, r))
        if r.solved:
            return r, trail
        st = r.state
    return r, trail


def table_fixpoint(st, wids=STRUCT):
    """構造の席を往復させ、何も増えなくなるまで回す（今の円卓の固定点）。"""
    st = st.copy(); t0 = time.perf_counter(); before = len(st.assign); fired = defaultdict(int)
    changed = True
    while changed:
        changed = False
        for wid in wids:
            r = seat(wid)(st)
            if r.status == "UNSAT":
                fired[wid] += 1
                r.fixed = len(r.state.assign) - before; r.seconds = time.perf_counter() - t0
                r.why = f"{seat(wid).name}：{r.why}"
                return r, dict(fired)
            if r.status == "SAT":
                fired[wid] += 1
                return r, dict(fired)
            if len(r.state.assign) > len(st.assign):
                fired[wid] += len(r.state.assign) - len(st.assign)
                st = r.state; changed = True
    r = _finish(st, before, t0)
    return r, dict(fired)


def compare_pair(st0, a, b, alone):
    """A→B を回し、B単独・A単独と比べて相性を一言で分類する。"""
    r, _ = run_seq(st0, [a, b])
    ra, rb = alone[a], alone[b]
    if ra.solved:
        kind = "Aだけで解ける"
    elif r.solved and not rb.solved:
        kind = "組んで初めて解けた"
    elif rb.solved and not r.solved:
        kind = "Aが情報を消した"
    elif r.solved and rb.solved:
        ratio = (r.seconds + ra.seconds) / max(rb.seconds, 1e-6)
        if r.conflicts is not None and rb.conflicts is not None and rb.conflicts > 0:
            cr = r.conflicts / rb.conflicts
            kind = f"同じ結果・衝突×{cr:.2f}" if abs(cr - 1) > 0.2 else "同じ結果・差なし"
        else:
            kind = "同じ結果・差なし" if 0.5 < ratio < 2 else f"同じ結果・時間×{ratio:.1f}"
    else:
        fx = len(r.state.assign) if not r.solved else 0
        kind = "どちらも解けず" + (f"（{fx}個確定）" if fx else "")
    return kind, r


def diagnose(st, wids=STRUCT, k=30):
    """止まったとき：「何が一つ分かれば、どの席が再び動くか」を探る（先読みの探り）。
    候補の変数に仮の値を置き、構造の席の往復がどう反応するかを見る。"""
    G = st.residual()
    occ = defaultdict(int)
    for c in G:
        for l in c:
            occ[abs(l)] += 1
    cands = sorted((v for v in occ if v not in st.assign), key=lambda v: -occ[v])[:k]
    forced, both_dead, unlock = [], [], []
    for v in cands:
        out = {}
        for b in (True, False):
            s2 = st.copy(); s2.assign[v] = b
            r, fired = table_fixpoint(s2, wids)
            out[b] = (r, fired)
        dead = {b for b in out if out[b][0].status == "UNSAT"}
        if dead == {True, False}:
            both_dead.append((v, out[True][0].why, out[False][0].why))
        elif dead:
            b = dead.pop()
            forced.append((v, not b, out[b][0].why))
        for b in (True, False):
            r, fired = out[b]
            if r.status != "UNSAT" and r.fixed > 1:
                unlock.append((r.fixed, v, b, fired))
    unlock.sort(reverse=True)
    return {"candidates": len(cands), "both_dead": both_dead, "forced": forced, "unlock": unlock[:3]}
