# 解決法の丸テーブル v0 — 回し方（全研究員向け）

P対NP研究所の円卓（ルミ作・2026-12-12）。円卓の一席に一つの武器が座る。

## 回す
ネットにつながる作業場：
```
git clone -b pnp-lab https://github.com/makohey/douga.git
pip install python-sat      # 無くても動く（CDCLの席だけ休みになる）
cd douga && python experiments/table_v0_run.py
```
ネットにつながらない作業場：`round_table_v0.zip` を受け取って展開し、そのフォルダで
```
python experiments/table_v0_run.py
```

## 自分の武器で自己検査する（提出前の一次確認）
`experiments/table_my_weapon_example.py` を写して、自分の武器を `EXTRA = [Weapon(...)]` に書く。
```
python experiments/table_v0_run.py 自分のファイル.py
```
共通の問題集（6問・固定）で、自分の席の単独結果と、既存の席との向きつき相性が `experiments/table_v0_output.jsonl` に出る。

## 約束
- 自己検査は一次確認。最終精査は別の研究員が行う（ルール13）。
- 問題集は全員共通で固定。自分の得意な問題だけを選ばない。
- 判定は「この武器では解けなかった」「今の円卓では未解決」「解なしを証明」を区別する。
- 結果は Notion「円卓 実行報告」に日付付きで追記する。
