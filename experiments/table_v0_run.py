"""解決法の丸テーブル v0 の実行（ルミ・2026-12-12）
使い方：
  python experiments/table_v0_run.py                    … 共通の問題集で全席を回す
  python experiments/table_v0_run.py my_weapon.py       … 自分の武器を足して自己検査（my_weapon.py に EXTRA = [Weapon(...)] を書く）
  python-sat が無い作業場でも動く（CDCLの席だけ休み）。
既知の問題で回し、単独・向きつき2つ組・円卓の往復・止まったときの診断を記録する。
出力：table_v0_output.jsonl（細かい数字）／table_v0_report.md（短い報告、Notionに載せる元）"""
import sys, json, itertools, time
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
try:
    from pysat.solvers import Solver
except ImportError:
    Solver = None
from pnplab.table import SEATS, STRUCT, State, seat, table_fixpoint, compare_pair, diagnose, run_seq
from pnplab.shelf import php, tseitin, random3, mix_relay, mirai_xor

# python-sat が無い作業場用：ランダム3-SATの正解は、python-sat 版の実測（2026-12-12）で確かめた値
KNOWN = {"ランダム3-SAT n=40 密度4.26 種4": "SAT", "ランダム3-SAT n=40 密度4.26 種0": "UNSAT"}

# 作り方から解なしと決まっている問題（鳩の巣・奇Tseitin・混合リレー・みらいの大域XOR）
BY_CONSTRUCTION = ("鳩の巣", "混合リレー", "みらいの大域XOR")

def truth(F, name=None):
    if Solver is None:
        if name in KNOWN:
            return KNOWN[name] + "（既知）"
        if name.startswith(BY_CONSTRUCTION) or (name.startswith("Tseitin") and name.endswith("奇")):
            return "UNSAT（作り方から）"
        from pnplab.core import truth as brute
        n = max(abs(l) for c in F for l in c)
        if n <= 24:
            return "SAT" if brute([frozenset(c) for c in F], n) else "UNSAT"
        return "未確認"
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        return "SAT" if s.solve() else "UNSAT"

def pick_random(sat_wanted, n=40, ratio=4.26):
    if Solver is None:
        seed = 4 if sat_wanted == "SAT" else 0
        _, F, nv, _ = random3(n, ratio, seed)
        return (f"ランダム3-SAT n={n} 密度{ratio} 種{seed}", F, nv)
    for seed in range(200):
        _, F, nv, _ = random3(n, ratio, seed)
        if truth(F) == sat_wanted:
            return (f"ランダム3-SAT n={n} 密度{ratio} 種{seed}", F, nv)

def problems():
    out = []
    name, F, n, _ = php(5); out.append((name, F, n))
    name, F, n, _ = tseitin(16, 1, True); out.append((name, F, n))
    name, F, n, _ = mix_relay(5); out.append((name, F, n))
    name, F, n, _ = mirai_xor(8); out.append((name, F, n))
    out.append(pick_random("SAT")); out.append(pick_random("UNSAT"))
    return out

# 席に残した武器：experiments/table_seats/ の *.py にある EXTRA は毎回自動で座る。
# 合格も不合格も同じ扱い（所長 2026-12-12）。単独でダメでも、組めば効くことがある。
# 自己検査：引数で渡したファイルの EXTRA も足す。
import runpy, glob, os
seat_files = sorted(glob.glob(os.path.join("experiments", "table_seats", "*.py"))) + sys.argv[1:]
for path in seat_files:
    extra = runpy.run_path(path).get("EXTRA", [])
    SEATS.extend(extra)
    if extra:
        print("足した席:", ", ".join(f"{w.wid} {w.name}" for w in extra), f"（{path}）")

rows = []
for name, F, n in problems():
    t0 = time.perf_counter()
    st0 = State(F, n=n)
    truth_v = truth(F, name)
    alone = {w.wid: w(st0) for w in SEATS}
    for w in SEATS:
        (w.good if alone[w.wid].solved else w.stuck).append(name)
    tab, fired = table_fixpoint(st0)
    diag = None
    if not tab.solved:
        diag = diagnose(tab.state)
    tc, _ = run_seq(tab.state, ["W04"]) if not tab.solved else (tab, None)
    pairs = {}
    for a, b in itertools.permutations([w.wid for w in SEATS], 2):
        kind, r = compare_pair(st0, a, b, alone)
        pairs[f"{a}->{b}"] = {"kind": kind, "status": r.status, "seconds": round(r.seconds, 4)}
    row = {"problem": name, "vars": n, "clauses": len(F), "truth": truth_v,
           "alone": {k: {"status": v.status, "short": v.short(), "label": v.label, "why": v.why,
                         "fixed": v.fixed, "seconds": round(v.seconds, 4), "conflicts": v.conflicts} for k, v in alone.items()},
           "table": {"status": tab.status, "short": tab.short(), "why": tab.why, "label": tab.label, "fired": fired},
           "table_cdcl": {"status": tc.status, "label": tc.label, "conflicts": tc.conflicts},
           "pairs": pairs,
           "diagnosis": None if diag is None else {
               "candidates": diag["candidates"],
               "both_dead": [list(x) for x in diag["both_dead"][:3]],
               "forced": [list(x) for x in diag["forced"][:5]],
               "unlock": [[fx, v, b, f] for fx, v, b, f in diag["unlock"]]},
           "wall": round(time.perf_counter() - t0, 2)}
    # 健全性の照合：解あり／解なしが正解と食い違ったら大声で
    tv = truth_v.replace("（既知）", "").replace("（作り方から）", "")
    for k, v in alone.items():
        if v.solved and tv in ("SAT", "UNSAT") and v.status != tv:
            print("!!! 食い違い", name, k, v.status, truth_v)
    if tab.solved and tv in ("SAT", "UNSAT") and tab.status != tv:
        print("!!! 食い違い 円卓", name, tab.status, truth_v)
    rows.append(row)
    print(f"{name}: 正解={truth_v} 円卓={tab.short()} 円卓+CDCL={tc.status} ({row['wall']}s)")

_out = {"seats": [{"id": w.wid, "name": w.name, "source": w.source, "condition": w.condition,
                   "takes": w.takes, "returns": w.returns, "kind": w.kind,
                   "good": w.good, "stuck": w.stuck} for w in SEATS], "rows": rows}
# リポジトリの決まりで *.json は除外対象なので、1行の .jsonl で保存する
with open("experiments/table_v0_output.jsonl", "w") as f:
    f.write(json.dumps(_out, ensure_ascii=False) + "\n")
print("saved")
