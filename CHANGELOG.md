# 変更履歴

## 2026-12-04（ルミ）④新点検 B1〜B6 と 干渉実験 v1.1 の本計測ハーネス
- 追加 `adversary/round_b/`：悪魔ちゃん作の B1〜B6 と実出力 `output.txt`。
  凍結したエンジン（easy.py 6a8e67e5…）で、答えを開く前に走らせた。誤判定 0。B4 は予告どおり未決のまま。
- 追加 `experiments/interference_v11.py`：サタンちゃんの解禁条件に合わせた本計測用。
  全腕 trace なしで計時、診断は別走行（--diag）。1問1腕で共通30秒枠（変換・判定・復元・検証・完全ソルバーへの切り替えまで込み）。
  「部品だけの確定」と「切り替え込みの確定」を別記録。計測順を毎回変えて5回、腕ごとにセット総時間の中央値。
  自己点検は本番と重ならない種の6問×6腕×2回で誤判定0。本番の問題セットはまだ受け取っていない（作問：みらい、鍵：サタンちゃん）。
  凍結ハッシュ：interference_v11.py 977527da…, interference.py 9de91d76…, easy.py 6a8e67e5…

## 2026-12-04（ルミ）候補①「難しい式に隠れた簡単さの量」
- 追加 `experiments/hidden_easy.py`（登録ページの条件どおり）と実出力。エンジンは変更なし（ハッシュ 6a8e67e5…）。
- 追加 `adversary/` の A2・A4（悪魔ちゃん作）、点検の記録 `adversary/calibration_output.txt`。

## 2026-12-04（ルミ）MIRAI-INTERFERENCE-01（提案：みらい）
- `pnplab/easy.py`：engine に trace 引数を追加（記録だけ。動きは変えない）。
  変更前のハッシュ 182c2c57…d9deb672cd、変更後 6a8e67e5…7f4040d4e3。
  記録あり・なしで判定が同じことを15問で確認。
- 追加 `experiments/interference.py`（生成・変換・比較腕 A〜D）、`interference_analyze.py`（集計）、実出力。

## 2026-12-04（ルミ）逆方向探索・簡単さの解剖
- 追加 `pnplab/easy.py`：簡単さエンジン。部品 U（単位伝播）・F（失敗リテラル）・A（自給自足の確定）・B（両方ダメなら解なし）・
  D（既定値）・R（符号の付け替えで Horn）・X（偶奇の掃き出し）・M（鳩と巣のマッチング）・G（推測で置く、解あり専用）。
  後戻りなし。G で推測した後は「解なし」と言わない。
- 追加 `pnplab/easy.py` の `backdoor(k)`：よく出る k 変数だけ 2^k 通り試す回復部品。
- 追加 `pnplab/shelf.py`：2-SAT、Horn-SAT（非Horn混ぜ）、XOR-SAT（普通節混ぜ）、(2+p)-SAT、鳩の巣の突然変異。
- 修正（途中で見つけた不具合）：
  - 偶奇の部品で、戻す操作が空節を出したときに見逃していた → 空節なら解なし（解消法なので健全）。
  - マッチングの部品が、雑音の全部正3節を鳩と取り違えていた → 長い節から先に鳩を選ぶ順番も試す。
- 追加 `experiments/anatomy.py`・`experiments/two_plus_p_scale.py` と実出力。

## 2026-12-04（ルミ）骨組み
- 共通実験台の最初の版（core・shelf・methods・runner・jenga・adversary・legacy）。
