"""逆方向探索・簡単さの解剖（所長発案、みらい整理の指令）— ルミ実装・実測。
python3 experiments/anatomy.py  （リポジトリの一番上で実行）。出力は experiments/anatomy_output.txt にも保存。

E1 解剖：2-SAT・Horn-SAT・XOR-SAT・鳩の巣を「簡単さエンジン」で解き、部品をジェンガで外して骨組みを出す。
         骨組みの費用が n とともにどう増えるかを、後戻りのある解き手（DPLL）と比べる。
E2 移植：同じ部品（後戻りなし）を一般のランダム3-SATへ。どれだけ「未決」になるか。
E3 突然変異：簡単な族に一度に一つだけ混ぜ物をして、簡単さが失われる境界と、
         「k 変数だけ全通り試す」部品で簡単さが回復する境界を測る。
正解は全列挙か minisat（評価のときだけ）。乱数種はすべて表示。
"""
import sys, os, time, statistics as st
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from pnplab import easy, shelf, core, jenga, methods as M
from pnplab.runner import run_one

OUT = []
def p(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)

def evaluate(method, probs):
    rows = []
    for name, F, n, info in probs:
        ans = core.truth(F, n)
        rows.append((ans, run_one(method, F, n, ans)))
    und = sum(r["verdict"] == "未決" for _, r in rows); wrong = sum(r["wrong"] for _, r in rows)
    return dict(n=len(rows), sat=sum(a for a, _ in rows), und=und, wrong=wrong,
                cost=st.mean(r["total"] for _, r in rows), sec=st.mean(r["sec"] for _, r in rows))

FAM = {
    "2-SAT（密度1.3）": lambda n, s: shelf.random2(n, 1.3, s),
    "Horn-SAT（密度0.8）": lambda n, s: shelf.random_horn(n, 0.8, s),
    "XOR-SAT（密度0.9）": lambda n, s: shelf.random_xorsat(n, 0.9, s),
}

def main():
    t0 = time.time()
    p("# 逆方向探索・簡単さの解剖　実出力"); p("")
    p("部品：" + "、".join(f"{k}={v}" for k, v in easy.PART_NAMES.items()))
    p("どの部品も多項式時間。エンジンは後戻りをしない。間違えそうなときは必ず「未決」と言う作り。")

    # ---------------- E1 ----------------
    p(""); p("## E1 解剖：部品を外していく（ジェンガ、3周、順番は固定種 0,1,2）")
    for fam, mk in list(FAM.items()) + [("鳩の巣", None)]:
        probs = [mk(60, s) for s in range(12)] if mk else [shelf.php(h) for h in (4, 5, 6, 7, 8)]
        full = evaluate(easy.engine(), probs)
        p(f"### {fam}：{full['n']} 問（解あり {full['sat']}）／全部品：未決 {full['und']}・誤り {full['wrong']}・平均費用 {full['cost']:.0f}")
        base, res, log = jenga.auto_jenga(lambda on: easy.engine(on), sorted(easy.ALL), probs, rounds=3, factor=1e9)
        for r in res:
            p(f"- 周回 順番 {r['order']} → 残った骨組み {''.join(r['fixed']) or '（なし）'}")
        for part in sorted(easy.ALL):
            alone = evaluate(easy.engine({part} | ({"U"} if part != "U" else set())), probs)
            p(f"  - 単独（＋単位伝播）{part} {easy.PART_NAMES[part]}：未決 {alone['und']}/{alone['n']}")
    p(""); p("### 骨組みの費用の伸び方（n を倍々に、各8問の平均）")
    p("| 族 | 方式 | n=40 | n=80 | n=160 |"); p("| --- | --- | --- | --- | --- |")
    for fam, mk, skel in (("2-SAT", FAM["2-SAT（密度1.3）"], "UAB"), ("Horn-SAT", FAM["Horn-SAT（密度0.8）"], "UR"),
                          ("XOR-SAT", FAM["XOR-SAT（密度0.9）"], "X")):
        for label, meth in ((f"骨組み {skel}", easy.engine(set(skel))), ("後戻りのある DPLL（予算3000決定）", M.dpll(budget=3000))):
            cells = []
            for n in (40, 80, 160):
                e = evaluate(meth, [mk(n, s) for s in range(8)])
                cells.append(f"費用 {e['cost']:,.0f}・未決 {e['und']}")
            p(f"| {fam} | {label} | " + " | ".join(cells) + " |")

    # ---------------- E2 ----------------
    p(""); p("## E2 移植：同じ部品を一般のランダム3-SATへ（全部品、後戻りなし、各10問、種0〜9）")
    p("| n | 密度 | 解あり | 推測Gなし 決定/未決/誤り | 推測Gあり 決定/未決/誤り | minisat 衝突(平均) |"); p("| --- | --- | --- | --- | --- | --- |")
    for n in (50, 100):
        for d in (2.0, 3.0, 3.5, 4.0, 4.26, 5.0, 6.0):
            probs = [shelf.random3(n, d, s) for s in range(10)]
            e0 = evaluate(easy.engine(easy.ALL - {"G"}), probs); e = evaluate(easy.engine(), probs)
            # minisat の衝突は費用（衝突+決定+伝播）とは別に取り直す
            conf = st.mean(run_one(M.solver("minisat22"), F, nn, core.truth(F, nn))["cost"].get("衝突", 0) for _, F, nn, _ in probs)
            p(f"| {n} | {d} | {e['sat']} | {e0['n']-e0['und']-e0['wrong']}/{e0['und']}/{e0['wrong']} | {e['n']-e['und']-e['wrong']}/{e['und']}/{e['wrong']} | {conf:.0f} |")
    p(""); p("### 回復の部品：よく出る k 変数だけ全通り（費用は 2^k 倍）。密度4.26、各6問（種0〜5）")
    p("| n | 解あり | k=0 | k=2 | k=4 | k=6 |"); p("| --- | --- | --- | --- | --- | --- |")
    for n in (50, 75, 100):
        probs = [shelf.random3(n, 4.26, s) for s in range(6)]
        cells = []
        for k in (0, 2, 4, 6):
            e = evaluate(easy.backdoor(k), probs); cells.append(f"決定 {e['n']-e['und']}/6・費用 {e['cost']:,.0f}")
        p(f"| {n} | {sum(core.truth(F, nn) for _, F, nn, _ in probs)} | " + " | ".join(cells) + " |")

    # ---------------- E3 ----------------
    p(""); p("## E3 突然変異：一度に一つだけ条件を変える（n=80、各20問、種0〜19）")
    muts = [
        ("2-SAT に3節を混ぜる（(2+p)-SAT、密度は解あり・解なしが半々になる境目の目安）", "p", (0.0, 0.1, 0.2, 0.3, 0.4, 0.6, 0.8),
         lambda x, s: shelf.two_plus_p(80, {0.0: 1.0, 0.1: 1.11, 0.2: 1.25, 0.3: 1.43, 0.4: 1.67, 0.6: 2.3, 0.8: 3.2}[x], x, s)),
        ("Horn に非Horn節を混ぜる（密度1.0）", "q", (0.0, 0.05, 0.1, 0.2, 0.3, 0.5), lambda x, s: shelf.random_horn(80, 1.0, s, nonhorn=x)),
        ("XOR-SAT に普通の3節を混ぜる（密度0.9）", "r", (0.0, 0.05, 0.1, 0.2, 0.3, 0.5), lambda x, s: shelf.random_xorsat(80, 0.9, s, orfrac=x)),
    ]
    for title, sym, xs, mk in muts:
        p(f"### {title}")
        p(f"| {sym} | 解あり | 全部品 未決 | ＋2変数全通り 未決 | ＋4変数全通り 未決 | ＋6変数全通り 未決 | 全部品の平均費用 |")
        p("| --- | --- | --- | --- | --- | --- | --- |")
        for x in xs:
            probs = [mk(x, s) for s in range(20)]
            es = [evaluate(easy.backdoor(k), probs) for k in (0, 2, 4, 6)]
            assert all(e["wrong"] == 0 for e in es)
            p(f"| {x} | {es[0]['sat']} | {es[0]['und']} | {es[1]['und']} | {es[2]['und']} | {es[3]['und']} | {es[0]['cost']:,.0f} |")
    p("### 鳩の巣の突然変異（数え上げ部品 M の効き方）")
    p("| 巣 | 禁止節を抜く | 雑音3節 | 正解 | エンジン | minisat 衝突（予算20万） |"); p("| --- | --- | --- | --- | --- | --- |")
    for h in (6, 8, 10):
        for drop, noise in ((0, 0), (0, 20), (1, 0), (3, 0)):
            prob = shelf.php_mut(h, drop, noise, seed=h)
            _, F, n, _ = prob; ans = core.truth(F, n)
            r = run_one(easy.engine(), F, n, ans); m = run_one(M.solver("minisat22", conflict_budget=200000), F, n, ans)
            p(f"| {h} | {drop} | {noise} | {'SAT' if ans else 'UNSAT'} | {r['verdict']}（{r['evidence'] if r['verdict']!='SAT' else '解を確認'}） | {m['cost'].get('衝突',0):,}・{m['verdict']} |")
    p(""); p(f"（全体の実行時間 {time.time()-t0:.0f} 秒）")
    open(os.path.join(os.path.dirname(__file__), "anatomy_output.txt"), "w").write("\n".join(OUT) + "\n")

if __name__ == "__main__":
    main()
