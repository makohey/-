"""自動ジェンガ（発案：所長）。崩れなければ外す。崩れたら戻して固定。崩れる部品だけが残る。

make(parts) で「その部品だけを使う案」を作れることが前提。
崩れの判定（既定）：誤りが1件でも出る／未決が増える／費用の合計が基準の 2 倍を超える。
外す順番で結果が変わることがあるので、順番を変えて何周か回す。
"""
import random
from .runner import run_one
from .core import truth


def score(method, problems, answers):
    wrong = und = total = 0
    for (name, F, n, info), ans in zip(problems, answers):
        r = run_one(method, F, n, ans)
        wrong += r["wrong"]; und += r["verdict"] == "未決"; total += r["total"]
    return dict(wrong=wrong, undecided=und, total=total)


def auto_jenga(make, parts, problems, rounds=3, factor=2.0, seed=0):
    answers = [truth(F, n) for _, F, n, _ in problems]
    base = score(make(frozenset(parts)), problems, answers)
    log = [f"全部品あり：誤り {base['wrong']}・未決 {base['undecided']}・費用 {base['total']:,}"]
    result = []
    for k in range(rounds):
        order = list(parts); random.Random(seed + k).shuffle(order)
        cur = set(parts); fixed = []; removed = []; steps = []
        for p in order:
            s = score(make(frozenset(cur - {p})), problems, answers)
            collapse = s["wrong"] > 0 or s["undecided"] > base["undecided"] or s["total"] > factor * base["total"]
            steps.append(f"{p}:{'崩れた→戻して固定' if collapse else '外せた'}（費用 {s['total']:,}、未決 {s['undecided']}、誤り {s['wrong']}）")
            if collapse: fixed.append(p)
            else: cur.discard(p); removed.append(p)
        result.append(dict(order="".join(order), fixed=sorted(fixed), removed=sorted(removed), steps=steps))
        log.append(f"周回{k+1} 順番 {''.join(order)} → 残った部品 {''.join(sorted(fixed))}")
    return base, result, log
