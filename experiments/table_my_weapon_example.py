"""自分の武器を丸テーブルに座らせる見本（自己検査用）。
  python experiments/table_v0_run.py experiments/table_my_weapon_example.py
で、共通の問題集に対して、この席の単独結果と、既存の席との向きつき相性が出る。
自己検査は提出前の一次確認。最終精査は別の研究員が行う（ルール13）。"""
from pnplab.table import Weapon, Result, _finish
import time

def pure_literal(st):
    """見本の武器：片方の符号でしか出てこない変数（純リテラル）を、その符号に決める。"""
    t0 = time.perf_counter(); st = st.copy(); before = len(st.assign)
    while True:
        G = st.residual()
        signs = {}
        for c in G:
            for l in c:
                signs.setdefault(abs(l), set()).add(l > 0)
        new = {v: s.pop() for v, s in signs.items() if len(s) == 1 and v not in st.assign}
        if not new:
            break
        st.assign.update(new)
    return _finish(st, before, t0)

EXTRA = [
    Weapon("X01", "純リテラル（見本）", "DPLL（1962）の基本操作",
           "片方の符号でしか出ない変数があるとき", "式＋確定値", "確定値（解を壊さない向き）",
           "channel", pure_literal),
]
