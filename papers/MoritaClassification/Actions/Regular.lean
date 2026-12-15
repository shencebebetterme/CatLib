module

public import papers.MoritaClassification.Actions.RankTen

/-! # Reading simple products from the regular right action

Right multiplication by a generator moves to the adjacent permutation and
keeps a stationary term exactly on a descent. The regular action then expands
products of any length, in particular the Gram words `Yᵥ* Yw`.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions

open Matrix

/-- The simple reached from the unit by the adjacent transposition `c`. -/
def generator (c : Color) : Fin 24 := rank24.mate c 0

/-- In the regular action, each of the chosen reduced words gives the simple
at the correspondingly numbered vertex, with multiplicity one. -/
theorem word_path : ∀ v j, rank24.paths (word v) 0 j = if v = j then 1 else 0 := by
  decide +kernel

/-- The right action moves by the adjacent transposition, and its height
function is the Coxeter length. Thus `rank24.N` is the usual Hecke rule. -/
theorem regular_step (v : Fin 24) (c : Color) :
    permutation (word (rank24.mate c v)) = (permutation [c]).trans (permutation (word v)) ∧
      rank24.height v = (word v).length := by
  have cert : ∀ v c,
      (∀ i, permutation (word (rank24.mate c v)) i = permutation (word v) (permutation [c] i)) ∧
      rank24.height v = (word v).length := by decide +kernel
  exact ⟨Equiv.ext (cert v c).1, (cert v c).2⟩

namespace Regular

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Fin 24 → Matrix ι ι ℤ)
    (unit : R 0 = 1)
    (rule : ∀ v c, R v * R (generator c) =
      R (rank24.mate c v) +
        if rank24.height (rank24.mate c v) < rank24.height v then R v else 0)

/-- A word acts by the ordered product of the generator matrices. -/
def act (u : List Color) := (u.map fun c => R (generator c)).prod

include rule in
theorem expand (v : Fin 24) (u : List Color) :
    R v * act R u = ∑ j, (rank24.paths u v j : ℤ) • R j := by
  induction u generalizing v with
  | nil => simp [act, Triple.paths, ite_smul]
  | cons c u ih =>
    change R v * (R (generator c) * act R u) = _
    rw [← Matrix.mul_assoc, rule, Matrix.add_mul, ih]
    by_cases h : rank24.height (rank24.mate c v) < rank24.height v <;>
      simp [h, Triple.paths, ih, add_smul, Finset.sum_add_distrib]

include rule unit in
theorem act_word (v : Fin 24) : act R (word v) = R v := by
  simpa [unit, word_path, ite_smul] using expand R rule 0 (word v)

include rule unit in
/-- Expand the product of two simples, dualizing the first. -/
theorem gram_word (sym : ∀ c, (R (generator c))ᵀ = R (generator c)) (v w : Fin 24) :
    (R v)ᵀ * R w =
      ∑ j, (rank24.paths ((word v).reverse ++ word w) 0 j : ℤ) • R j := by
  have tr : (act R (word v))ᵀ = act R (word v).reverse := by
    simp [act, transpose_list_prod, Function.comp_def, sym, List.map_reverse]
  rw [← act_word R unit rule v, ← act_word R unit rule w, tr, ← expand R rule, unit,
    Matrix.one_mul]
  simp [act]

/-- The support of the rank-ten internal end `1 ⊕ [2132] ⊕ [12321]`. -/
def support (j : Fin 24) : ℕ :=
  (if j = 0 then 1 else 0) + (if j = 18 then 1 else 0) + (if j = 21 then 1 else 0)

include rule unit in
theorem gram_eq (sym : ∀ c, (R (generator c))ᵀ = R (generator c))
    (m : ι) (diag : ∀ j, R j m m = (support j : ℤ)) (v w : Fin 24) :
    ((R v)ᵀ * R w) m m = RankTen.gram v w := by
  rw [gram_word R unit rule sym]
  simp only [Matrix.sum_apply, Matrix.smul_apply, diag]
  simp [support, mul_add, mul_ite,
    Finset.sum_add_distrib, RankTen.gram]

end Regular

end CatLib.MoritaClassification.Actions
