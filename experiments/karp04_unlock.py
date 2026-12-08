"""武器1「解錠機」の盲検実測（ルミ・2026-12-09）
悪魔ちゃんの武器1：復元→色札→ジェンガ→数え上げ/偶奇。
盲検：h も PHP由来も伏せ、クリークグラフだけ渡す。前回(karp04_blind)は「復元→素Hall」で未決だった。
今回は 復元→【盲目で補助変数消去(Davis-Putnam, 生成数予算つき)】→Hall を繋ぐ。
問い：h を知らず、消去規則だけで exact3-PHP から鳩を復活させ、Hall を発火できるか。
"""
import sys, time
from collections import defaultdict
sys.path.insert(0, "."); sys.path.insert(0, "experiments")
from karp_clique import cnf_to_clique
from karp04_triangle import recover_from_graph
from karp04_blind import exact3_encode, shuffle_graph
from knuth_duel import nvars
from pnplab.easy import matching_unsat
from pnplab.core import Cost
from pysat.solvers import Solver

def dp_eliminate(F, max_gen=2, max_width=99, budget=10000):
    """盲目の補助変数消去：生成数 pq が小さい変数から存在量化消去（充足保存）。
    どれが補助変数かは知らない——「低出現・消去コスト小」を規則だけで選ぶ。
    返り: (消去後CNF, 消去した変数数)。"""
    F = [set(c) for c in F]
    elim = 0
    while elim < budget:
        pos = defaultdict(list); neg = defaultdict(list)
        for i, c in enumerate(F):
            for l in c:
                (pos if l > 0 else neg)[abs(l)].append(i)
        vars_ = set(pos) | set(neg)
        # 生成数 pq 最小の変数を選ぶ（pq<=p+q なら節数非増加）
        best = None; cand = None
        for v in vars_:
            p = len(pos.get(v, [])); q = len(neg.get(v, []))
            if p == 0 or q == 0:  # 純リテラルは別処理（ここでは触らない）
                continue
            gen = p * q
            if gen > max_gen:
                continue
            if best is None or gen < best:
                best = gen; cand = v
        if cand is None:
            break
        v = cand
        posc = [F[i] for i in pos[v]]; negc = [F[i] for i in neg[v]]
        new = []; abort = False
        for a in posc:
            for b in negc:
                r = (a - {v}) | (b - {-v})
                if any(-l in r for l in r):  # トートロジー除去
                    continue
                if len(r) > max_width:
                    abort = True; break
                new.append(r)
            if abort: break
        if abort:
            # この変数は幅超過。max_gen を使い切ったら終わるよう、候補から外すため打ち切り
            break
        idxs = set(pos[v]) | set(neg[v])
        F = [c for i, c in enumerate(F) if i not in idxs] + new
        # 重複・トートロジー掃除
        seen = set(); G = []
        for c in F:
            fc = frozenset(c)
            if fc in seen or any(-l in c for l in c):
                continue
            seen.add(fc); G.append(set(c))
        F = G
        elim += 1
    return [tuple(c) for c in F], elim

def hall_fires(F):
    cost = Cost()
    try:
        return matching_unsat([frozenset(c) for c in F], cost), cost.total()
    except Exception as e:
        return False, 0

def cadical(F):
    with Solver(name="cadical153", bootstrap_with=[list(c) for c in F]) as s:
        s.conf_budget(2_000_000); r = s.solve_limited(); st = s.accum_stats()
        v = "UNSAT" if r is False else ("SAT" if r else "打切り")
        return v, st.get("conflicts", 0)

if __name__ == "__main__":
    from knuth_duel import gen_php
    print("=== 武器1「解錠機」盲検：復元→盲目消去→Hall ===")
    print("（h も PHP由来も伏せる。前回の『復元→素Hall』は全h未決だった）\n")
    for h in (3, 4, 5, 6, 7, 8):
        F = gen_php(h); F3, _ = exact3_encode(F, nvars(F))
        adj, _, _ = cnf_to_clique(F3); V = len(adj)
        adjS = shuffle_graph(adj, seed=200 + h)
        t0 = time.perf_counter()
        ok, Frec, why = recover_from_graph(adjS, V)
        if not ok:
            print(f"■ PHP({h+1},{h}) V={V}: 復元✗ {why}\n"); continue
        # 前回相当：復元直後に素Hall
        hall0, _ = hall_fires(Frec)
        # 本命：盲目で補助変数消去 → Hall
        Felim, ne = dp_eliminate(Frec, max_gen=2, max_width=h + 1)
        hall1, hops = hall_fires(Felim)
        rec_elim_wall = time.perf_counter() - t0
        # 対照：消去後CaDiCaL と 消去なしCaDiCaL
        cv1, cc1 = cadical(Felim)
        cv0, cc0 = cadical(Frec)
        print(f"■ PHP({h+1},{h}) exact3 V={V} 復元節={len(Frec)}")
        print(f"   復元直後の素Hall: {'発火(UNSAT)' if hall0 else '未決'}")
        print(f"   盲目消去: {ne}変数消去 → 残{len(Felim)}節  → Hall: {'★発火(UNSAT)' if hall1 else '未決'} (ops={hops:,})")
        print(f"   消去後CaDiCaL={cv1} 衝突{cc1:,}  / 消去なしCaDiCaL={cv0} 衝突{cc0:,}  全{rec_elim_wall:.2f}s\n")
