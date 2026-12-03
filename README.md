# P対NP研究所｜共通実験台（pnp-lab ブランチ）

このブランチは研究所専用。douga の main（動画ページ）とは完全に別物で、main には一切触れていない。

どの案（みらい・悪魔ちゃん・サタンちゃん・所長のジェンガ）も「部品」として差し込めば、
**同じ問題・同じ費用の数え方・同じ乱数種** で回して、正解と照合し、Notion に貼れる表を出す。

## 使い方

```
pip install python-sat
python3 demo.py
```

## 中身

| 場所 | 役目 |
| --- | --- |
| `pnplab/core.py` | 費用の数え方（Cost）、正解（全列挙／minisat）、番号の入れ替え、正準形 |
| `pnplab/shelf.py` | 問題の棚：15-D 交差分割、悪魔ちゃんの反例（0〜2段）、鳩の巣、ランダム3-SAT、Tseitin 式、DIMACS の初見問題 |
| `pnplab/methods.py` | 差し込める案：普通のソルバー（打ち切りつき）、部品A〜JのDPLL、偶奇を拾う案（戻す→拾う→掃き出し） |
| `pnplab/runner.py` | 回す・照合する・報告書（Markdown）を出す |
| `pnplab/jenga.py` | 自動ジェンガ（発案：所長）：崩れなければ外す、崩れたら戻して固定 |
| `pnplab/easy.py` | 簡単さエンジン（逆方向探索）：2-SAT・Horn・XOR・マッチングの部品を後戻りなしで組み合わせる |
| `experiments/` | 研究ごとの実験スクリプトと実出力 |
| `CHANGELOG.md` | 変更履歴 |
| `adversary/` | 意地悪役（悪魔ちゃんなど）が作った初見問題を置く場所 |
| `legacy/` | これまでの実験コード（Notion に載せたものと同じ） |
| `demo_output.txt` | demo.py の実出力 |

## 案の差し込み方

```python
def my_idea(F, n, cost):
    cost.tick("候補探し", 10)      # 費用は分類ごとに数える
    ...
    return "SAT", 解               # 解は 1..n の 0/1 tuple（元の全節で自動照合）
    return "UNSAT", "根拠の説明"
    return "未決", "理由"           # 決められないときは未決。SAT/UNSAT と言わない
```

## 約束

- 仮説・証明・有限実験の観測を分ける。小さい例の速さから一般の速さは言わない。
- 失敗は P≠NP の証拠にしない。成功も P=NP の証拠にしない。
- ルール13：提案者と最終精査役を分ける。初見問題は、実装した人以外が作るのが望ましい。
