/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:12:49 +08:00
-/
module

public import CatLib.Models.TambaraYamagami.Realization
public import CatLib.TensorCategory.Pivotal.SimpleNormalization

/-!
# Spherical structures for both signs of the duality dimension

Choose a square root of the group order and normalize the simple comparisons
with the double dual. The only nonsimple product to check is the square of
the extra line. Frobenius reciprocity for pivotal pairs rotates each channel
to a map between simple objects. The same scalar corrects every channel,
and the total trace forces that scalar to be one.
-/

@[expose] public section
noncomputable section
namespace CatLib.TambaraYamagami
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

universe u
variable {A k : Type u} [AddCommGroup A] [DecidableEq A] [Fintype A]
    [Field k] [IsAlgClosed k] (χ : A → A → kˣ) (τ : k) [IsParameterPair χ τ]

local notation "T" => Category χ τ
local notation "L" => line χ τ
local notation "M" => line χ τ Label.duality

private theorem trace_square (j : 𝟭 T ≅ doubleDual T)
    (d : ∀ a, quantumDimension k (j.hom.app (L (.grp a))) = 1) :
    quantumDimension k (j.hom.app (M ⊗ M)) = Fintype.card A := by
  let := Fintype.ofEquiv _ (simpleEquiv χ τ)
  have coeff (x : Label A) : Module.finrank k ((simpleEquiv χ τ x).rep ⟶ M ⊗ M) =
      fusion .duality .duality x :=
    (Linear.homCongr k (SimpleClass.repOfIso (L x)) (Iso.refl _)).finrank_eq.trans
      (line_multiplicity χ τ _ _ x)
  have tr (x : Label A) : quantumDimension k (j.hom.app (simpleEquiv χ τ x).rep) =
      quantumDimension k (j.hom.app (L x)) :=
    quantumDimension_conjugate k (SimpleClass.repOfIso (L x)) _ _
      (j.hom.naturality (SimpleClass.repOfIso (L x)).hom)
  rw [quantumDimension_natural_sum, ← (simpleEquiv χ τ).sum_comp, sum_label]
  simp [coeff, tr, d, fusion]

private theorem square_comparison (j : 𝟭 T ≅ doubleDual T)
    (d : ∀ a, quantumDimension k (j.hom.app (L (.grp a))) = 1)
    (sq : quantumDimension k (j.hom.app M) ^ 2 = (Fintype.card A : k)) :
    j.hom.app (M ⊗ M) = (j.hom.app M ⊗ₘ j.hom.app M) ≫ (doubleDualTensor M M).hom := by
  apply tensor_of_simple_rotation k j M M
  · rw [← pow_two, sq, trace_square χ τ j d]
  · intro i t nt
    have pos : 0 < Module.finrank k (i.rep ⟶ M ⊗ M) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨t, nt⟩
    obtain ⟨x,rfl⟩ := (simpleEquiv χ τ).surjective i
    let e : (simpleEquiv χ τ x).rep ≅ L x := SimpleClass.repOfIso _
    rw [(Linear.homCongr k e (Iso.refl (M ⊗ M))).finrank_eq, line_multiplicity] at pos
    cases x with
    | duality => exact (Nat.lt_irrefl 0 pos).elim
    | grp a =>
      let w : (Mᘁ : T) ≅ M := rightDualIso (HasRightDual.exact (X := M)) (linePairing χ τ .duality)
      let u : (Mᘁ : T) ⊗ (simpleEquiv χ τ (.grp a)).rep ≅ M :=
        (w ⊗ᵢ e) ≪≫ dualityTensorGroup χ τ a
      exact ⟨Simple.of_iso u, (quantumDimension_conjugate k e _ _
        (j.hom.naturality e.hom)).trans (d a)⟩

private theorem tensor_comparison (j : 𝟭 T ≅ doubleDual T)
    (d : ∀ a, quantumDimension k (j.hom.app (L (.grp a))) = 1)
    (sq : quantumDimension k (j.hom.app M) ^ 2 = (Fintype.card A : k))
    (a b : Label A) : j.hom.app (L a ⊗ L b) =
      (j.hom.app (L a) ⊗ₘ j.hom.app (L b)) ≫ (doubleDualTensor (L a) (L b)).hom := by
  have aux {x y z : Label A} (e : L x ⊗ L y ≅ L z)
      (h : quantumDimension k (j.hom.app (L z)) =
        quantumDimension k (j.hom.app (L x)) * quantumDimension k (j.hom.app (L y))) :
      j.hom.app (L x ⊗ L y) =
        (j.hom.app (L x) ⊗ₘ j.hom.app (L y)) ≫ (doubleDualTensor (L x) (L y)).hom := by
    let : Simple (L x ⊗ L y) := Simple.of_iso e
    apply simpleLift_eq_of_trace_eq k (X := L x ⊗ L y) (j.app _)
      ((j.app (L x) ⊗ᵢ j.app (L y)) ≪≫ doubleDualTensor _ _)
    exact (quantumDimension_conjugate k e _ _ (j.hom.naturality e.hom)).trans
      (h.trans (quantumDimension_tensor k _ _).symm)
  cases a <;> cases b
  · exact aux (groupTensorGroup χ τ _ _) (by rw [d,d,d,one_mul])
  · exact aux (groupTensorDuality χ τ _) (by rw [d,one_mul])
  · exact aux (dualityTensorGroup χ τ _) (by rw [d,mul_one])
  · exact square_comparison χ τ j d sq

/-- Either square root of the group order is the dimension of the extra
line in a spherical pivotal structure. All group lines have dimension one. -/
theorem exists_spherical_dimension {δ : k} (hδ : δ ^ 2 = Fintype.card A) :
    ∃ p : PivotalStructure T, p.IsSpherical ∧
      (∀ a : A, pivotalDimension k p (L (.grp a)) = 1) ∧ pivotalDimension k p M = δ := by
  have nz : δ ≠ 0 := by
    intro h
    exact IsParameterPair.card_ne_zero (χ := χ) (τ := τ) (by rw [← hδ, h]; simp)
  let weight : Label A → k := fun x => if x = .duality then δ else 1
  have hw (i) : weight ((simpleEquiv χ τ).symm i) ≠ 0 := by
    unfold weight
    split <;> simp [nz]
  obtain ⟨j,hj⟩ := exists_comparison_of_dimensions k (weight ∘ (simpleEquiv χ τ).symm) hw
  have dim (x : Label A) : quantumDimension k (j.hom.app (L x)) = weight x := by
    let e : (simpleEquiv χ τ x).rep ≅ L x := SimpleClass.repOfIso _
    exact (quantumDimension_conjugate k e _ _ (j.hom.naturality e.hom)).symm.trans
      ((hj _).trans (congrArg weight ((simpleEquiv χ τ).symm_apply_apply x)))
  have d (a : A) : quantumDimension k (j.hom.app (L (.grp a))) = 1 := dim (.grp a)
  have m : quantumDimension k (j.hom.app M) = δ := dim .duality
  have sq : quantumDimension k (j.hom.app M) ^ 2 = (Fintype.card A : k) := by rw [m,hδ]
  let p := pivotal_of_tensor_simples_over k j (fun i l => by
    obtain ⟨a,rfl⟩ := (simpleEquiv χ τ).surjective i
    obtain ⟨b,rfl⟩ := (simpleEquiv χ τ).surjective l
    let e : (simpleEquiv χ τ a).rep ≅ L a := SimpleClass.repOfIso _
    let f : (simpleEquiv χ τ b).rep ≅ L b := SimpleClass.repOfIso _
    apply (cancel_mono ((doubleDual T).map (e.hom ⊗ₘ f.hom))).mp
    rw [← j.hom.naturality, tensor_comparison χ τ j d sq, Category.assoc,
      ← doubleDualTensor_natural, Functor.id_map, ← Category.assoc, tensorHom_comp_tensorHom,
      show e.hom ≫ j.hom.app (L a) = j.hom.app (simpleEquiv χ τ a).rep ≫ (doubleDual T).map e.hom
        from j.hom.naturality e.hom,
      show f.hom ≫ j.hom.app (L b) = j.hom.app (simpleEquiv χ τ b).rep ≫ (doubleDual T).map f.hom
        from j.hom.naturality f.hom, ← tensorHom_comp_tensorHom, Category.assoc])
  refine ⟨p, spherical_of_simple_dimensions k p ?_, d, m⟩
  intro X hX
  obtain ⟨a, ha⟩ := (simpleEquiv χ τ).surjective (SimpleClass.of X)
  let e : X ≅ L a := (SimpleClass.repOfIso X).symm ≪≫
    eqToIso (congrArg SimpleClass.rep ha.symm) ≪≫ SimpleClass.repOfIso _
  let g : (Xᘁ : T) ≅ L (dual a) := (dualIso e).symm ≪≫
    rightDualIso (HasRightDual.exact (X := L a)) (linePairing χ τ a)
  exact (quantumDimension_conjugate k e _ _ (j.hom.naturality e.hom)).trans
    ((dim a).trans ((show weight a = weight (dual a) by cases a <;> rfl).trans
    ((dim _).symm.trans (quantumDimension_conjugate k g _ _ (j.hom.naturality g.hom)).symm)))

end CatLib.TambaraYamagami
