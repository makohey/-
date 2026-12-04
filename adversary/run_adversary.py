"""意地悪役の初見問題を、正解を見ずにエンジンにかける。python3 adversary/run_adversary.py"""
import sys, os, glob
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from pnplab import easy, shelf, core, methods as M
for path in sorted(glob.glob(os.path.join(os.path.dirname(__file__), "*.cnf"))):
    name, F, n, _ = shelf.load_dimacs(path)
    print(f"■ {name}（変数{n}・節{len(F)}）")
    for label, m in (("エンジン G なし", easy.engine(easy.ALL - {"G"})), ("エンジン G あり", easy.engine()),
                     ("＋1変数全通り", easy.backdoor(1)), ("＋2変数全通り", easy.backdoor(2)),
                     ("＋4変数全通り", easy.backdoor(4)), ("minisat", M.solver("minisat22"))):
        tr = {"shared": set()}
        c = core.Cost(); v, ev = m(F, n, c)
        print(f"  {label}: {v}｜{ev if v != 'SAT' else '解 ' + ''.join(map(str, ev))}｜費用 {c.total():,}")
        if v == "SAT": assert core.satisfies(F, ev), "SAT と言った解が式を満たさない！"
