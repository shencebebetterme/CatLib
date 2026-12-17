/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:44:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.CanonicalAlgebraComponents

/-! # The diagonal decomposition and trace of the canonical algebra (EGNO 7.21.6)

The two actions of the factors give the same simple module objects. Schur's
lemma then computes every multiplicity of the internal end algebra. Summing
the diagonal traces gives the sum of squared norms.
-/

@[expose] public section
noncomputable section
namespace CatLib.CanonicalAlgebra

open CategoryTheory MonoidalCategory MonoidalLeftAction ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false


open FusionCenter Limits
attribute [local instance 2000] RightRigidCategory.rightDual
attribute [local instance] Abelian.hasFiniteBiproducts Fintype.ofFinite

variable (k : Type*) [Field k] [IsAlgClosed k] {E M : Type*}
  [Category* E] [FusionCategory k E] [Category* M] [Abelian M] [Linear k M]
  [MonoidalLeftAction E M] [LinearModuleCategory E M k]
  {m : M} {A : E} (h : ModuleInternalHom E m m A)
  {I : Type*} [Fintype I] (s : I ↪ SimpleClass M)
  (X Y Z : I → E) [∀ i, ExactPairing (X i) (Y i)]
  (e : ∀ i, X i ⊙ₗ m ≅ (s i).rep) (f : ∀ i, Z i ⊙ₗ m ≅ (s i).rep)
  (labels : I × I ≃ SimpleClass E) (pair : ∀ i j, (labels (i,j)).rep ≅ Y i ⊗ Z j)

include s X e f pair h in
/-- Each diagonal pair occurs once, and every off-diagonal multiplicity vanishes. -/
def diagonalDecomposition : A ≅ ⨁ fun i => Y i ⊗ Z i := by
  classical
  let μ (t : SimpleClass E) : ℕ := if (labels.symm t).1 = (labels.symm t).2 then 1 else 0
  have dim (t : SimpleClass E) : Module.finrank k (t.rep ⟶ A) = μ t * Module.finrank k (t.rep ⟶ t.rep) := by
    obtain ⟨⟨i,j⟩,rfl⟩ := labels.surjective t
    let L := Linear.homCongr k (pair i j) (Iso.refl A) ≪≫ₗ
      orbitEquiv k h (X i) (Y i) (Z j) ≪≫ₗ Linear.homCongr k (f j) (e i)
    rw [L.finrank_eq, finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff,
      SimpleClass.of_rep, SimpleClass.of_rep, finrank_endomorphism_simple_eq_one k, mul_one]
    simp only [μ, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq]
    by_cases eq : i = j <;> simp [eq, eq_comm]
  let v (i : I) : (t : SimpleClass E) × Fin (μ t) := ⟨labels (i,i), ⟨0, by simp [μ]⟩⟩
  have vb : Function.Bijective v := by
    constructor
    · intro i j eq
      exact congrArg Prod.fst (labels.injective (congrArg Sigma.fst eq))
    · rintro ⟨t,n⟩
      obtain ⟨⟨i,j⟩,rfl⟩ := labels.surjective t
      by_cases ij : i = j
      · subst j
        exact ⟨i, Sigma.ext rfl (heq_of_eq (Fin.ext (by change 0 = n.val; have := n.isLt; simp [μ] at this; omega)))⟩
      · have tooSmall := n.isLt
        simp [μ, ij] at tooSmall
  let : Finite (SimpleClass E) := Finite.of_equiv _ labels
  let d := (IsMultifusionCategory.semisimple (k := k) A).isoSimpleBiproduct k μ dim
  exact d ≪≫ (biproduct.whiskerEquiv (g := fun t : (a : SimpleClass E) × Fin (μ a) => t.1.rep)
    (Equiv.ofBijective v vb) (fun i => pair i i)).symm

omit [IsAlgClosed k] in
/-- The quantum trace of any map into a double dual is the sum of the traces
of its components in a finite direct sum. -/
theorem trace_decomposition {I : Type*} [Fintype I] {W : I → E} (d : A ≅ ⨁ W)
    (q : A ⟶ (doubleDual E).obj A) :
    quantumDimension k q = ∑ i, quantumDimension k ((biproduct.ι W i ≫ d.inv) ≫ q ≫
        (doubleDual E).map (d.hom ≫ biproduct.π W i)) := by
  classical
  let inc (i) := biproduct.ι W i ≫ d.inv
  let pr (i) := d.hom ≫ biproduct.π W i
  have total : ∑ i, pr i ≫ inc i = 𝟙 A := by
    simp only [pr,inc,Category.assoc,← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π W _)]
    rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have split : q = ∑ i, pr i ≫ (inc i ≫ q) := by
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp,total,Category.id_comp]
  change quantumDimensionLinear k A q = _
  conv_lhs => rw [split, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (TensorCategory.unitEndEquiv (k := k) (C := E)).symm
  rw [leftQuantumTrace_cyclic]
  simp only [inc, pr, Category.assoc]

variable (φ : RightModules.dualRegular (endAlgebra h).X ≅ RightModules.regular (endAlgebra h).X)
  [Simple m] [∀ i, Simple (X i)] [∀ i, Simple (Z i)]
  [∀ i, ExactPairing (Y i) (X i)] (T : I → E)
  [∀ i, ExactPairing (Z i) (T i)] [∀ i, ExactPairing (T i) (Z i)]

include e f pair T s in
/-- The trace of the double-dual comparison of the canonical end algebra
is the sum of the squared norms of the orbit objects. -/
theorem trace_eq_sum (lift : ∀ i, X i ≅ (doubleDual E).obj (X i)) :
    quantumDimension k (comparison k h φ).hom = ∑ i, squaredNormOfIso k (lift i) := by
  classical
  let d := diagonalDecomposition k h s X Y Z e f labels pair
  rw [trace_decomposition k d]
  apply Finset.sum_congr rfl
  intro i _
  exact component k h φ (T := T i) (e i) (f i) (lift i) _ _ (by simp)

end CatLib.CanonicalAlgebra
