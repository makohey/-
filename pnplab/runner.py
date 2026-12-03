"""回す・照合する・報告書を出す。"""
import time, random, json, statistics as st
from .core import Cost, truth, satisfies, relabel


def run_one(method, F, n, ans):
    cost = Cost()
    t = time.perf_counter()
    try:
        verdict, ev = method(F, n, cost)
    except RecursionError:
        verdict, ev = "未決", "再帰が深すぎた"
    sec = time.perf_counter() - t
    if verdict == "SAT" and not satisfies(F, ev):
        verdict, ev = "未決", "SATと言ったが解が元の式を満たさない（誤りとして記録）"
        wrong = True
    else:
        wrong = (verdict == "SAT" and not ans) or (verdict == "UNSAT" and ans)
    return dict(verdict=verdict, evidence=ev if verdict != "SAT" else "解を元の全節で確認", wrong=wrong,
                correct=(verdict == "SAT") == ans and verdict != "未決", cost=dict(cost.c), total=cost.total(), sec=sec)


def run(methods, problems, shuffles=0, seed=20261204):
    """methods: {名前: 案}, problems: shelf の (名前, F, n, 情報) のリスト。
    shuffles>0 なら番号と節順を入れ替えた版も回す（同じ問題として扱い、初見の件数には足さない）。"""
    rng = random.Random(seed); rows = []
    for name, F, n, info in problems:
        ans = truth(F, n)
        versions = [("元の番号", F)] + [(f"入れ替え{i+1}", relabel(F, n, rng)[0]) for i in range(shuffles)]
        for vname, G in versions:
            rec = dict(problem=name, family=info.get("family"), n=n, m=len(G), answer="SAT" if ans else "UNSAT", version=vname)
            for mname, m in methods.items():
                rec[mname] = run_one(m, G, n, ans)
            rows.append(rec)
    return rows


def report(rows, methods, title="実測"):
    """Notion にそのまま貼れる Markdown の表"""
    out = [f"## {title}", "", "| 問題 | 変数 | 節 | 正解 | " + " | ".join(methods) + " |",
           "| --- | --- | --- | --- | " + " | ".join("---" for _ in methods) + " |"]
    for r in rows:
        if r["version"] != "元の番号": continue
        cells = []
        for m in methods:
            x = r[m]; mark = "✗誤" if x["wrong"] else ("○" if x["correct"] else "未決")
            cells.append(f"{mark} {x['verdict']}・費用{x['total']:,}・{x['sec']*1e3:.1f}ms")
        out.append(f"| {r['problem']} | {r['n']} | {r['m']} | {r['answer']} | " + " | ".join(cells) + " |")
    out.append("")
    for m in methods:
        X = [r[m] for r in rows]
        out.append(f"- {m}：正しい {sum(x['correct'] for x in X)}／未決 {sum(x['verdict']=='未決' for x in X)}／誤り {sum(x['wrong'] for x in X)}（{len(X)} 件、入れ替え版を含む）")
    return "\n".join(out)
