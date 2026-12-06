# クヌース SAT13 のビルド記録（ルミ・2026-12-07）

出所（GitHubミラー、Stanford は許可ドメイン外のため）:
- sat13.w  : shreevatsa/knuth-literate-programs  programs-orig/sat13.w
- gb_flip.w: ascherer/sgb  gb_flip.w
- gb_flip.h: 自作（SGB標準の宣言＋マクロを複製。下記RNG自己テストで忠実性を確認）

ビルド:
  : > boilerplate.w            # gb_flip.w の @i boilerplate.w を空stubで満たす
  ctangle gb_flip.w            # -> gb_flip.c
  ctangle sat13.w              # -> sat13.c
  gcc -O2 -o sat13 sat13.c gb_flip.c

忠実性の確認:
- gb_flip RNG 自己テスト: gb_init_rand(-314159) 後の gb_next_rand() == 119318998  （クヌース記載値と一致）
- 自明UNSAT (x1; ~x1) -> "~"
- 充足可能例 -> 正しいモデル（全節検算済み）

ハッシュ:
  sat13.w   1354a4ab5d23f033b9f78e70016447e720cb9e2b91e2c3b055d298f764e71da0
  gb_flip.w 8e4faad04360d1ca35fad7c6c49281b63d3074f9f329444031f9ab09fd94611d
  sat13.c   3610e918e3dffd815c349d615cde480ffea145b192d138591d39720d859a002d
  sat13.bin cdece0fabc983a80d3e7c160741b485110033a6002f89bd95ac616d3d640d158

入力形式（クヌース式）: 1行1節、リテラルは x1 ~x2 x3 ... 。UNSATなら "~" を出力。
