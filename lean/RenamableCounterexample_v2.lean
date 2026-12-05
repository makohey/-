/-
  RenamableCounterexample v2（改良案：ルミ／元：悪魔ちゃん v1）
  【機械確認済み】悪魔ちゃんの Lean 4.24.0 環境で、ファイル全体がエラー・警告なしで通った（2026-12-06）。
  #print axioms：sorry 由来の公理なし。残るのは標準の propext・Quot.sound のみ。F'_eq と F'_horn は公理ゼロ。
  （書いたのはルミ。ルミの環境では Lean を動かせないため、確認は悪魔ちゃんの環境だけ）

  v1 からの変更（v1 の結論は変えない）
    1. 反転を関数 flipVar で定義し、「F' は F の x を反転したもの」を定理 F'_eq として機械に確かめさせる。
    2. 割り当てを Nat → Bool で受け取る。変数2以降を黙って固定する評価をやめる。
    3. 一般の補題「反転は充足可能性を保つ」（evalCNF_flipVar）を足す。F' が解なしなのは、この補題と F の解なしから導く。

  確かめていないこと（v1 と同じ）
    一般の定理「R が決めるのはちょうど付け替え可能な式」は証明していない。
    定義が意図した意味と合っているかの確認は、人の仕事として残る。
-/

/-- リテラル：変数番号と正負 -/
inductive Lit where
  | pos : Nat → Lit
  | neg : Nat → Lit
deriving DecidableEq, Repr

abbrev Clause := List Lit
abbrev CNF := List Clause

def Lit.isPos : Lit → Bool
  | .pos _ => true
  | .neg _ => false

/-- 割り当て a のもとでのリテラルの値（全ての変数を扱う） -/
def Lit.eval (a : Nat → Bool) : Lit → Bool
  | .pos i => a i
  | .neg i => !(a i)

def evalCNF (a : Nat → Bool) (f : CNF) : Bool :=
  f.all (fun c => c.any (Lit.eval a))

/-- Horn 条件：1節あたり正のリテラルが最大1個 -/
def hornClause (c : Clause) : Bool :=
  (c.filter Lit.isPos).length ≤ 1

def hornCNF (f : CNF) : Bool :=
  f.all hornClause

/-- 変数 v の符号を反転する（付け替え） -/
def Lit.flip (v : Nat) : Lit → Lit
  | .pos i => if i = v then .neg i else .pos i
  | .neg i => if i = v then .pos i else .neg i

def flipVar (v : Nat) (f : CNF) : CNF :=
  f.map (fun c => c.map (Lit.flip v))

/-- 割り当ての側で変数 v を反転する -/
def flipAssign (v : Nat) (a : Nat → Bool) : Nat → Bool :=
  fun i => if i = v then !(a i) else a i

/-- 元の式 F = (x∨y) ∧ (¬x) ∧ (¬y)、x = 変数0、y = 変数1 -/
def F : CNF := [[.pos 0, .pos 1], [.neg 0], [.neg 1]]

/-- F' = (¬x∨y) ∧ (x) ∧ (¬y)（手書き。下の F'_eq で F との関係を機械に確かめさせる） -/
def F' : CNF := [[.neg 0, .pos 1], [.pos 0], [.neg 1]]

/-- 変更1：F' は F の変数0を反転したもの -/
theorem F'_eq : flipVar 0 F = F' := by decide

/-- 補題：反転したリテラルを a で読む ＝ 元のリテラルを反転した割り当てで読む -/
theorem Lit.eval_flip (v : Nat) (a : Nat → Bool) (l : Lit) :
    (l.flip v).eval a = l.eval (flipAssign v a) := by
  cases l with
  | pos i => by_cases h : i = v <;> simp [Lit.flip, Lit.eval, flipAssign, h]
  | neg i => by_cases h : i = v <;> simp [Lit.flip, Lit.eval, flipAssign, h]

/-- 変更3：反転した式を a で読む ＝ 元の式を反転した割り当てで読む（だから充足可能性は変わらない） -/
theorem evalCNF_flipVar (v : Nat) (a : Nat → Bool) (f : CNF) :
    evalCNF a (flipVar v f) = evalCNF (flipAssign v a) f := by
  simp [evalCNF, flipVar, List.all_map, List.any_map, Function.comp_def, Lit.eval_flip]

/-- 変更2：F は全ての割り当てで偽（割り当ては Nat → Bool。使うのは a 0 と a 1 だけ） -/
theorem F_unsat : ∀ a : Nat → Bool, evalCNF a F = false := by
  intro a
  cases h0 : a 0 <;> cases h1 : a 1 <;> simp [evalCNF, F, Lit.eval, h0, h1]

/-- F' も解なし：補題と F_unsat から導く（全列挙ではなく、付け替えが解の有無を保つことから） -/
theorem F'_unsat : ∀ a : Nat → Bool, evalCNF a F' = false := by
  intro a
  rw [← F'_eq, evalCNF_flipVar]
  exact F_unsat (flipAssign 0 a)

/-- F' は Horn -/
theorem F'_horn : hornCNF F' = true := by decide

/-- 参考：F そのものは Horn ではない（付け替えが要る） -/
theorem F_not_horn : hornCNF F = false := by decide
