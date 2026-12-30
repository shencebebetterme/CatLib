/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:38:52 +08:00
-/
module

public import CatLib.Modular.WZW.TiltingDimension
public import CatLib.Modular.WZW.AdjointSummands
public import CatLib.Modular.WZW.SurvivingGenerators

/-! # Indecomposable summands carrying the highest tensor weight

The total highest weight need not lie in the alcove. Each fundamental
weight used as a tensor factor must be available at the fixed parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType.LongestAction
open CategoryTheory Limits MonoidalCategory QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
attribute [local instance] Abelian.hasFiniteBiproducts
variable {t : DynkinType} {k : ℕ} (h : t.LongestAction k)
local notation "I" => Fin t.rank

/-- Weights attained at the unique top degree of a tensor word, with the
same upper bound on the levels of all its weights. -/
private def topDegrees : AddSubmonoid (I → ℕ) where
  carrier a := ∃ X : h.AlcoveTensors, ProbeTop X.obj.obj.obj (fun i => (a i : ℤ)) ∧
    BoundedAbove X.obj.obj.obj (t.level a)
  zero_mem' := by
    refine ⟨𝟙_ h.AlcoveTensors, ⟨⟨(), rfl⟩, fun _ _ => rfl⟩, fun _ => ?_⟩
    change t.signedLevel 0 ≤ _
    rw [map_zero]
    exact Int.natCast_nonneg _
  add_mem' := by
    rintro a b ⟨X,p,q⟩ ⟨Y,u,v⟩
    refine ⟨X ⊗ Y,?_,?_⟩
    · simp only [Pi.add_apply, Nat.cast_add]
      exact p.tensor u
    · rw [t.level_add]
      exact q.tensor v

private theorem mem_topDegrees (a : I → ℕ) (ha : ∀ i, a i ≠ 0 → t.comark i ≤ k) :
    a ∈ h.topDegrees := by
  have e : (∑ i, a i • (Pi.single i 1 : I → ℕ)) = a := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← e]
  apply AddSubmonoid.sum_mem
  intro i _
  by_cases hi : a i = 0
  · rw [hi, zero_smul]
    exact h.topDegrees.zero_mem
  apply AddSubmonoid.nsmul_mem
  let b := t.fundamental k ⟨i,ha i hi⟩
  have : Simple b.integrableModule.obj := inferInstanceAs (Simple b.alcoveModule)
  exact ⟨h.alcoveTensor b, ProbeTop.simple (X := b.integrableModule)
    b.alcoveVector_highest b.coord_factorial_ne_zero, b.integrable_level⟩

/-- Every type-one retract can be regarded as an object in the generated
category. No choice of a decomposition in the subcategory is needed. -/
abbrev alcoveSummand {Y : h.AlcoveTensors} {V : t.TypeOneModules k}
    (r : Retract V Y.obj.obj.obj) : h.AlcoveTensors :=
  let A : h.Modules := ⟨V,h.cactus.good.prop_of_mono r.i Y.obj.obj.property⟩
  let s := liftRetract h.cactus.good.ι A Y.obj.obj r
  let B : h.RibbonAmbient := ⟨A,h.balancing.ribbonObjects.prop_of_mono s.i Y.obj.property⟩
  ⟨B,.retract (liftRetract h.balancing.ribbonObjects.ι B Y.obj s) Y.property⟩

instance alcoveBiproducts : HasFiniteBiproducts h.AlcoveTensors := by
  have := h.ambientTensorCategory
  exact inferInstanceAs (HasFiniteBiproducts (RigidTensorClosure h.alcoveGenerators).FullSubcategory)

instance alcoveBinaryBiproducts : HasBinaryBiproducts h.AlcoveTensors :=
  hasBinaryBiproducts_of_finite_biproducts _

/-- The indecomposable objects used in the dimension test are exactly the
intrinsically indecomposable objects of the generated tensor category. -/
theorem alcoveTensor_indecomposable_iff (X : h.AlcoveTensors) :
    Indecomposable X ↔ Indecomposable X.obj.obj.obj := by
  have := h.ambientTensorCategory
  let F := h.alcoveClosure.ι ⋙ h.balancing.ribbonObjects.ι ⋙ h.cactus.good.ι
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  have refl (Y : h.AlcoveTensors) (z : IsZero (F.obj Y)) : IsZero Y := by
    rw [IsZero.iff_id_eq_zero]
    apply F.map_injective
    rw [F.map_id,F.map_zero]
    exact z.eq_of_src _ _
  constructor
  · intro d
    refine ⟨fun z => d.1 (refl X z),?_⟩
    intro U V e
    let A := h.alcoveSummand (Y := X) (V := U)
      ⟨biprod.inl ≫ e.inv,e.hom ≫ biprod.fst,by simp⟩
    let B := h.alcoveSummand (Y := X) (V := V)
      ⟨biprod.inr ≫ e.inv,e.hom ≫ biprod.snd,by simp⟩
    have i : X ≅ A ⊞ B := F.preimageIso (e ≪≫ (F.mapBiprod A B).symm)
    exact (d.2 A B i).imp (F.map_isZero) (F.map_isZero)
  · intro d
    refine ⟨fun z => d.1 (F.map_isZero z),?_⟩
    intro A B e
    exact (d.2 _ _ (F.mapIso e ≪≫ F.mapBiprod A B)).imp (refl A) (refl B)

/-- Split off the summand detecting the top vector, retaining both its integral
weight and its maximality. This works for arbitrary multiplicities of the
available fundamental weights, even far beyond the first affine wall. -/
theorem exists_indecomposable_top (a : I → ℕ)
    (ha : ∀ i, a i ≠ 0 → t.comark i ≤ k) :
    ∃ X : h.AlcoveTensors, Indecomposable X.obj.obj.obj ∧
      ProbeTop X.obj.obj.obj (fun i => (a i : ℤ)) ∧
      BoundedAbove X.obj.obj.obj (t.level a) ∧
      (∃ v, GradedHighest a X.obj.obj.obj.obj v) ∧
      ((h.alcoveRibbon.trace (𝟙 X)).asHom ≠ 0 ↔ t.level a ≤ k) := by
  obtain ⟨Y,p,b⟩ := h.mem_topDegrees a ha
  let U := Y.obj.obj.obj
  obtain ⟨j,hj⟩ := p.1
  let z := U.obj.p.basis j
  have hz : GradedHighest a U.obj z :=
    highest_of_degree U (⟨a, le_rfl⟩ : Weight t (t.level a))
      (by change U.obj.p.proj (fun i => (a i : ℤ)) (U.obj.p.basis j) = _
          rw [WeightBasis.proj_basis, ite_eq_left hj]) (U.obj.p.basis.ne_zero j) p.le
  obtain ⟨n,V,d,⟨e⟩⟩ := (LocallyFinite.finite_length ℂ U).exists_indecomposable_decomposition
  obtain ⟨i,hi⟩ := Weight.exists_projection_ne hz.ne_zero V e
  let r : Retract (V i) U := ⟨biproduct.ι V i ≫ e.inv,e.hom ≫ biproduct.π V i,by simp⟩
  let X := h.alcoveSummand (Y := Y) r
  have hx := hz.map r.r.hom hi
  have hb := b.of_mono r.i
  refine ⟨X,d i,⟨degree_of_proj (V i) hx.proj hx.ne_zero,?_⟩,hb,⟨_,hx⟩,
    alcoveTensor_dim_ne_zero_iff_level (X := X) (d i) a hx.proj hx.ne_zero hb⟩
  intro u hu
  obtain ⟨j',hj'⟩ := degree_in_mono r.i u
  rw [← hj'] at hu ⊢
  exact p.2 j' hu

end CatLib.WZW.DynkinType.LongestAction
