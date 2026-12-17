/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Rigidity
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Categorical

/-! # Right modules for the internal ends of Theorem 6.1

Only the multiplication by the three generators in the original category is
required. We transfer it to arbitrary semisimple actions, compute the Gram
matrix at a simple with one of the prescribed internal ends, and apply this
to the regular module of any separable multiplication on that object.
-/

@[expose] public section

noncomputable section

namespace CatLib.MoritaClassification.Actions

open CategoryTheory MonoidalCategory MonoidalLeftAction Matrix
open scoped Classical MonoidalLeftAction

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem Model.gram_action {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : Model) (R : Fin 24 → Matrix ι ι ℤ) (base : R 0 = 1)
    (rule : ∀ v c, R v * R (generator c) =
      R (rank24.mate c v) +
        if rank24.height (rank24.mate c v) < rank24.height v then R v else 0)
    (sym : ∀ c, (R (generator c))ᵀ = R (generator c))
    (m : ι) (diag : ∀ j, R j m m = (r.profile j : ℤ)) (v w : Fin 24) :
    ((R v)ᵀ * R w) m m = r.gram v w := by
  rw [Regular.gram_word R base rule sym]
  simp only [Matrix.sum_apply, Matrix.smul_apply, diag]
  simp only [Model.gram, Matrix.of_apply, weighted_eq, Nat.cast_sum, Nat.cast_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact smul_eq_mul _ _

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C]
    (e : Fin 24 ≃ SimpleClass C) (unit : (e 0).rep ≅ 𝟙_ C)
    (sd : ∀ c, ((e (generator c)).rep)ᘁ ≅ (e (generator c)).rep)
    (fusion : ∀ v c j, Module.finrank k
      ((e j).rep ⟶ (e v).rep ⊗ (e (generator c)).rep) = rank24.N c v j)

section Action

variable {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Fintype (SimpleClass M)] (ss : ∀ X : M, IsFiniteSemisimple X)

include ss fusion in
theorem generator_rule (v : Fin 24) (c : Color) :
    let R := fun i => moduleActionMatrix (M := M) k (e i).rep
    R v * R (generator c) = R (rank24.mate c v) +
      if rank24.height (rank24.mate c v) < rank24.height v then R v else 0 := by
  let := SimpleClass.fintype k C
  dsimp only
  rw [← moduleActionMatrix_tensor k ss, moduleActionMatrix_expand k, ← e.sum_comp]
  simp only [fusion, Triple.N, Matrix.of_apply, Nat.cast_add, add_smul, Finset.sum_add_distrib]
  by_cases h : rank24.height (rank24.mate c v) < rank24.height v <;>
    simp [h, ite_smul]

include ss unit fusion in
/-- Once the three generators match, the matrix of every simple coincides
with the product of generator matrices in its reduced expression. -/
theorem Model.product_of_action (r : Model) (f : Fin r.rank ≃ SimpleClass M)
    (hf : ∀ c i j, moduleActionMatrix k (e (generator c)).rep (f i) (f j) =
      (r.triple.N c i j : ℤ)) (v : Fin 24) (i j : Fin r.rank) :
    moduleActionMatrix k (e v).rep (f i) (f j) = (r.triple.product (word v) i j : ℤ) := by
  let R := fun i => moduleActionMatrix (M := M) k (e i).rep
  have h₀ : R 0 = 1 := by
    rw [← moduleActionMatrix_unit (C := C) (M := M) k]
    ext a b
    exact congrArg Nat.cast (Linear.homCongr k (Iso.refl a.rep)
      ((actionRight C b.rep).mapIso unit)).finrank_eq
  have eq (w : List Color) (l : Fin r.rank) :
      Regular.act R w (f l) (f j) = (r.triple.product w l j : ℤ) := by
    induction w generalizing l with
    | nil => simp [Regular.act, Triple.product, Matrix.one_apply]
    | cons c w ih =>
      change (R (generator c) * Regular.act R w) (f l) (f j) =
        ((r.triple.N c * r.triple.product w) l j : ℤ)
      rw [Matrix.mul_apply, Matrix.mul_apply, Nat.cast_sum, ← f.sum_comp]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [ih, Nat.cast_mul]
      exact congrArg (· * _) (hf c l b)
  have h := eq (word v) i
  rw [Regular.act_word R h₀ (generator_rule k e fusion ss)] at h
  exact h

include ss unit sd fusion in
/-- If the internal end of a simple `m` has the multiplicities of row `r`,
then all three generator matrices are those of the corresponding action. -/
theorem Model.action_of_diagonal (r : Model) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (m : SimpleClass M)
    (diag : ∀ i, Module.finrank k (m.rep ⟶ (e i).rep ⊙ₗ m.rep) = r.profile i) :
    ∃ f : Fin r.rank ≃ SimpleClass M, f r.root = m ∧ ∀ c i j,
      moduleActionMatrix k (e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ) := by
  let R := fun i => moduleActionMatrix (M := M) k (e i).rep
  have iso {X Y : C} (h : X ≅ Y) :
      moduleActionMatrix (M := M) k X = moduleActionMatrix (M := M) k Y := by
    ext i j
    exact congrArg Nat.cast (Linear.homCongr k (Iso.refl i.rep)
      ((actionRight C j.rep).mapIso h)).finrank_eq
  have h₀ : R 0 = 1 := (iso unit).trans (moduleActionMatrix_unit k)
  have sym : ∀ c, (R (generator c))ᵀ = R (generator c) :=
    fun c => (moduleActionMatrix_rightDual k ss _).symm.trans (iso (sd c))
  let F : Matrix (Fin 24) (SimpleClass M) ℤ := Matrix.of fun v i => R v i m
  have gram : F * Fᵀ = r.gram := by
    ext v w
    have d : ∀ i, R i m m = (r.profile i : ℤ) :=
      fun i => congrArg Nat.cast (diag i)
    exact r.gram_action R h₀ (generator_rule k e fusion ss) sym m d v w
  obtain ⟨f, hf⟩ := IntegralGram.equiv F r.incidence r.extraction (gram.trans r.gram_factor)
    r.extraction_left (RankTen.dominates k e ss irr m)
    (fun i j => Int.natCast_nonneg _) (fun i j => Int.natCast_nonneg _)
  refine ⟨f, ?_, r.recover R h₀ (generator_rule k e fusion ss) m f hf⟩
  have h : R 0 (f r.root) m = r.incidence 0 r.root := hf 0 r.root
  have one : r.incidence 0 r.root = 1 := by
    change (r.triple.paths [] r.root r.root : ℤ) = 1
    simp [Triple.paths]
  rw [h₀, Matrix.one_apply, one] at h
  by_contra ne
  simp [ne] at h

include ss unit sd fusion in
/-- The rank of any indecomposable semisimple action with a simple `m`
whose internal end has the multiplicities recorded in row `r`. -/
theorem Model.rank_of_diagonal (r : Model) (irr : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (m : SimpleClass M)
    (diag : ∀ i, Module.finrank k (m.rep ⟶ (e i).rep ⊙ₗ m.rep) = r.profile i) :
    Fintype.card (SimpleClass M) = r.rank := by
  obtain ⟨f, _⟩ := Model.action_of_diagonal k e unit sd fusion ss r irr m diag
  exact (Fintype.card_congr f.symm).trans (Fintype.card_fin _)

end Action

include unit sd fusion in
/-- The root can be chosen to represent the regular right module. -/
theorem Model.pointed_action_of_algebra (r : Model) (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : ∀ i, Module.finrank k ((e i).rep ⟶ A.X) = r.profile i) :
    ∃ f : Fin r.rank ≃ SimpleClass (RightModules A.X),
      Nonempty ((f r.root).rep ≅ RightModules.regular A.X) ∧ ∀ c i j,
      moduleActionMatrix k (e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ) := by
  let := RightModules.finiteAbelian k A
  let := SimpleClass.fintype k (RightModules A.X)
  let ss := RightModules.semisimple_of_fusion k sep
  have conn : Module.finrank k (𝟙_ C ⟶ A.X) = 1 :=
    (Linear.homCongr k unit.symm (Iso.refl A.X)).finrank_eq.trans ((obj 0).trans r.profile_unit)
  let irr := RightModules.indecomposable_of_separable_of_finrank_one k A.X sep conn
  let S := RightModules.regular A.X
  let : Simple S := RightModules.simple_regular_of_finrank_one k A.X (ss _) conn
  let m := SimpleClass.of S
  suffices ∀ i, Module.finrank k (m.rep ⟶ (e i).rep ⊙ₗ m.rep) = r.profile i by
    obtain ⟨f, root, hf⟩ := Model.action_of_diagonal k e unit sd fusion ss r irr m this
    exact ⟨f, ⟨eqToIso (congrArg SimpleClass.rep root) ≪≫ SimpleClass.repOfIso S⟩, hf⟩
  intro i
  let X := (e i).rep
  have adj : Module.finrank k (X ⊙ₗ S ⟶ S) = Module.finrank k (X ⟶ A.X) :=
    (LinearAdjunction.homEquiv k (rightModuleMonad A.X).adj X S).finrank_eq.symm
  rw [(ss _).finrank_simple_swap k m]
  exact (Linear.homCongr k ((actionLeft _ X).mapIso (SimpleClass.repOfIso S))
    (SimpleClass.repOfIso S)).finrank_eq.trans (adj.trans (obj i))

include unit sd fusion in
/-- Any separable multiplication on the internal end of row `r` gives a
category of right modules with precisely the listed three generator matrices. -/
theorem Model.action_of_algebra (r : Model) (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : ∀ i, Module.finrank k ((e i).rep ⟶ A.X) = r.profile i) :
    ∃ f : Fin r.rank ≃ SimpleClass (RightModules A.X), ∀ c i j,
      moduleActionMatrix k (e (generator c)).rep (f i) (f j) = (r.triple.N c i j : ℤ) := by
  obtain ⟨f, _, hf⟩ := r.pointed_action_of_algebra k e unit sd fusion A sep obj
  exact ⟨f, hf⟩

include unit sd fusion in
/-- Any separable multiplication on the internal end of row `r` gives a
category of right modules of the rank shown in that row. -/
theorem Model.rank_of_algebra (r : Model) (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : ∀ i, Module.finrank k ((e i).rep ⟶ A.X) = r.profile i) :
    Nat.card (SimpleClass (RightModules A.X)) = r.rank := by
  obtain ⟨f, _⟩ := Model.action_of_algebra k e unit sd fusion r A sep obj
  exact (Nat.card_congr f.symm).trans (Nat.card_fin _)

include unit sd fusion in
/-- Any separable multiplication on `1 ⊕ [2132] ⊕ [12321]` gives a category
of right modules of rank ten, as asserted by Theorem 9.1. -/
theorem RankTen.rank_of_algebra (A : Mon C) (sep : IsSeparableAlgebraObject A.X)
    (obj : ∀ i, Module.finrank k ((e i).rep ⟶ A.X) = Regular.support i) :
    Nat.card (SimpleClass (RightModules A.X)) = 10 := by
  rw [Model.support_eq_profile] at obj
  exact Model.rank_of_algebra k e unit sd fusion .r10 A sep obj

end CatLib.MoritaClassification.Actions
