/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.Pivotal.BalancedMultiplicity
public import CatLib.FusionCategory.Dimension.DimensionMatrix

/-! # Nonvanishing of the global dimension of a fusion category (EGNO 7.21.12)

Choose balanced comparisons on the simples. Signed tensor multiplicities give
integral matrices; reciprocity for pivotal pairs transposes these matrices.
The global dimension acts on the dimension vector by an integral Gram matrix
whose unit contribution is one.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Matrix
open scoped Matrix ComplexOrder
namespace CatLib.FusionCenter
open PivotalPair
attribute [local instance 2000] RightRigidCategory.rightDual
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C]

omit [CharZero k] in
private theorem unit_norm (s : (fusionUnitClass (C := C) k).rep ≅
    (doubleDual C).obj (fusionUnitClass (C := C) k).rep) : squaredNormOfIso k s = 1 := by
  let g := fusionUnitClassRepIso (C := C) k
  let e := (unitRightDual (C := C)).symm
  let x := selfDualLift (transportSelfDuality g e)
  have dim : quantumDimension k x.hom = 1 := by
    rw [quantumDimension_conjugate k g _ _ (selfDualLift_transport g e)]
    change (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (leftQuantumTrace (doubleDualUnit.hom)) = 1
    rw [leftQuantumTrace_doubleDualUnit, map_one]
  have bal : Balanced x := (TensorCategory.unitEndEquiv (C := C) (k := k)).symm.injective
    (quantumDimension_conjugate k (transportSelfDuality g e) _ _ (selfDualLift_dual _))
  rw [squaredNormOfIso_independent k s x, squaredNorm_of_balanced k bal, dim, one_pow]

private def signed (A B : PivotalPair C) : ℤ :=
  2 * (Module.finrank k (homSpace k A B) : ℤ) - Module.finrank k (A.obj ⟶ B.obj)

private theorem signed_character [Fintype (SimpleClass C)] (p : 𝟭 C ≅ doubleDual C)
    (hp : ∀ i : SimpleClass C, Balanced (p.app i.rep)) (X : PivotalPair C) [Simple X.obj]
    (hX : Balanced X.lift) (j : SimpleClass C) :
    ∑ l : SimpleClass C, (signed k (simplePair p l) (X ⊗ simplePair p j) : k) *
      quantumDimension k (p.hom.app l.rep) =
      quantumDimension k X.lift.hom * quantumDimension k (p.hom.app j.rep) := by
  have eq := dimension_eq_intertwiner_sum k p (X ⊗ simplePair p j) hp
    (tensorLift_trace_balanced (X := X.obj) (Y := j.rep) k X.lift (p.app j.rep) hX (hp j))
  have hdim : quantumDimension k (X ⊗ simplePair p j).lift.hom = _ :=
    quantumDimension_tensor (X := X.obj) (Y := j.rep) k X.lift.hom (p.hom.app j.rep)
  rw [hdim] at eq
  simpa only [signed, simplePair, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using eq.symm

private theorem signed_reciprocity (p : 𝟭 C ≅ doubleDual C)
    (hp : ∀ i : SimpleClass C, Balanced (p.app i.rep)) (i j l : SimpleClass C) :
    signed k (simplePair p l) (dual (simplePair p i) ⊗ simplePair p j) =
      signed k (simplePair p j) (simplePair p i ⊗ simplePair p l) := by
  let X := simplePair p i
  let D := dual X
  let J := simplePair p j
  let L := simplePair p l
  let := simple_rightDual k i.rep
  have ht := tensorLift_trace_balanced (X := (i.repᘁ : C)) (Y := j.rep) k (dualIso (p.app i.rep)).symm (p.app j.rep)
    (hp i).dual (hp j)
  have hpos : Module.finrank k (homSpace k L (D ⊗ J)) = Module.finrank k (homSpace k J (X ⊗ L)) :=
    (intertwiner_finrank_swap k p (D ⊗ J) hp ht l).trans (homReciprocity k J X L).finrank_eq
  have hall : Module.finrank k (l.rep ⟶ (i.repᘁ : C) ⊗ j.rep) =
      Module.finrank k (j.rep ⟶ i.rep ⊗ l.rep) :=
    (simple_hom_finrank_swap k l.rep _).trans (tensorLeftHomLinearEquiv k j.rep i.rep (i.repᘁ : C) l.rep).finrank_eq
  unfold signed
  rw [hpos]
  exact congrArg (_ - ·) (congrArg ((↑) : ℕ → ℤ) hall)

/-- Integer tensor multiplicities on balanced double-dual pairs give a common
dimension vector for multiplication and its transpose. -/
private theorem dimension_matrices [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    ∃ (d : SimpleClass C → k) (M : SimpleClass C → Matrix (SimpleClass C) (SimpleClass C) ℤ),
      (∀ i, d i ≠ 0) ∧ d (fusionUnitClass k) ^ 2 = 1 ∧
      (∀ i, squaredNormOfIso k (s i) = d i ^ 2) ∧
      (∀ i, (Int.castRingHom k).mapMatrix (M i) *ᵥ d = d i • d) ∧
      (∀ i, (Int.castRingHom k).mapMatrix (M i).transpose *ᵥ d = d i • d) := by
  classical
  choose b hb using fun i : SimpleClass C => exists_balanced_simple k i.rep
  obtain ⟨p, he⟩ := exists_natIso_extending_simples k (F := doubleDual C) b
  have hp (i : SimpleClass C) : Balanced (p.app i.rep) := by
    rw [show p.app i.rep = b i from Iso.ext (he i)]
    exact hb i
  let d (i : SimpleClass C) := quantumDimension k (p.hom.app i.rep)
  let M (i : SimpleClass C) : Matrix (SimpleClass C) (SimpleClass C) ℤ :=
    fun j l => signed k (simplePair p l) (simplePair p i ⊗ simplePair p j)
  let u := fusionUnitClass (C := C) k
  let (i : SimpleClass C) : Simple (simplePair p i).obj := inferInstanceAs (Simple i.rep)
  have hl (i : SimpleClass C) : (Int.castRingHom k).mapMatrix (M i) *ᵥ d = d i • d :=
    funext fun j => signed_character (X := simplePair p i) k p hp (hp i) j
  have hr (i : SimpleClass C) : (Int.castRingHom k).mapMatrix (M i).transpose *ᵥ d = d i • d := by
    funext j
    let : Simple (dual (simplePair p i)).obj := simple_rightDual k i.rep
    have e := signed_character k p hp (dual (simplePair p i)) (hp i).dual j
    have hdim : quantumDimension k (dual (simplePair p i)).lift.hom = d i :=
      congrArg (TensorCategory.unitEndEquiv (C := C) (k := k)).symm (hp i).symm
    change ∑ l, (M i l j : k) * d l = d i * d j
    simpa only [signed_reciprocity k p hp i j, hdim, M, d] using e
  have hu : d u ^ 2 = 1 := (squaredNorm_of_balanced k (hp u)).symm.trans (unit_norm k _)
  exact ⟨d, M, fun i => simple_quantumDimension_ne_zero (X := i.rep) k (p.app i.rep), hu,
    fun i => (squaredNormOfIso_independent k (s i) (p.app i.rep)).trans
      (squaredNorm_of_balanced k (hp i)), hl, hr⟩

/-- The global dimension of any fusion category over an algebraically closed
field of characteristic zero is nonzero, for every choice of comparisons. -/
theorem categoricalDimOfIso_ne_zero
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) : categoricalDimOfIso k s ≠ 0 := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  obtain ⟨d, M, hne, hu, hsq, hl, hr⟩ := dimension_matrices k s
  have hd : d ≠ 0 := fun h => hne (fusionUnitClass k) (congrFun h _)
  unfold categoricalDimOfIso
  simp_rw [hsq]
  exact dimension_sum_ne_zero (fusionUnitClass k) M d d hd hu hl hr

/-- Over the complex numbers every simple paired squared norm is a strictly
positive real, irrespective of the double-dual comparison (EGNO 7.21.12). -/
theorem squaredNormOfIso_positive {D : Type*} [Category* D] [FusionCategory ℂ D]
    (s : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) (i : SimpleClass D) :
    ∃ r : ℝ, 0 < r ∧ squaredNormOfIso ℂ (s i) = (r : ℂ) := by
  classical
  let : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass D)
  obtain ⟨d, M, hne, _, hsq, hl, hr⟩ := dimension_matrices ℂ s
  have hd : d ≠ 0 := fun h => hne i (congrFun h i)
  let A := (Int.castRingHom ℂ).mapMatrix (M i)
  let B := (Int.castRingHom ℂ).mapMatrix (M i).transpose
  have ba : B.conjTranspose = A := by ext j l; simp [B, A, Matrix.conjTranspose]
  have hstar : (star d) ᵥ* A = star (d i) • star d := by
    have h := congrArg star (hr i)
    rw [Matrix.star_mulVec] at h
    change (star d) ᵥ* B.conjTranspose = star (d i • d) at h
    simpa only [ba, star_smul] using h
  have eq : star (d i) = d i := by
    apply mul_right_cancel₀ (show (star d) ⬝ᵥ d ≠ 0 from fun h => hd (dotProduct_star_self_eq_zero.mp h))
    calc
      _ = (star (d i) • star d) ⬝ᵥ d := (smul_dotProduct ..).symm
      _ = star d ⬝ᵥ (A *ᵥ d) := by rw [← hstar, dotProduct_mulVec]
      _ = _ := by rw [show A *ᵥ d = d i • d from hl i, dotProduct_smul]; rfl
  refine ⟨Complex.normSq (d i), Complex.normSq_pos.mpr (hne i), ?_⟩
  rw [hsq i, pow_two, ← Complex.mul_conj]
  exact congrArg (d i * ·) eq.symm

end CatLib.FusionCenter
