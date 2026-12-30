/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:36:19 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.CategoryTheory.Dagger.Polar.Model
public import CatLib.CategoryTheory.Dagger.Polar.Sum
public import CatLib.CategoryTheory.Linear.BilinearLift
public import CatLib.TensorCategory.Unitary.Twist

/-! # A metric on the tensor bifunctor

Orthogonalize the linear extension of the tensor product on the category
of pairs. For a ribbon category the resulting metric and its pullback
along the crossing have an invariant sum, since the double crossing
acts isometrically by balancing. No metric on triple products is assumed.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedCategory CStarCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem DaggerFrame.semisimpleDagger {A I : Type*} [Category* A] [Preadditive A] [Linear ℂ A]
    [DaggerCategory A] {S : I → A} (d : DaggerFrame S) : SemisimpleDagger A := by
  intro X
  let e := (Fintype.equivFin (d.index X)).symm
  let R := d.parts X
  refine ⟨_, fun i => S (d.label X (e i)), fun i f => ⟨_, (d.restore _ f).symm⟩, ⟨{
    proj := fun i => R.proj (e i)
    incl := fun i => R.incl (e i)
    self := fun i => R.self (e i)
    other := fun h => R.other (e.injective.ne h)
    total := (e.sum_comp (fun j => R.proj j ≫ R.incl j)).trans R.total }⟩⟩

namespace CStarCategory
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [CStarCategory C]

/-- Orthogonalization in the two independent variables. -/
theorem exists_tensor_metric (C : Type*) [Category* C] [FusionCategory ℂ C] [CStarCategory C] :
    ∃ (M : C → C → C) (u : ∀ X Y : C, X ⊗ Y ≅ M X Y),
      ∀ {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ (u X' Y').hom ≫ dagger (u X' Y').hom =
        (u X Y).hom ≫ dagger (u X Y).hom ≫ dagger (dagger f ⊗ₘ dagger g) := by
  let d := DaggerFrame.ofFusion C
  let a := d.tensor d
  let : ∀ U V : LinearTensorProduct ℂ C C, FiniteDimensional ℂ (U ⟶ V) :=
    fun U V => inferInstanceAs (FiniteDimensional ℂ
      (TensorProduct ℂ (U.left ⟶ V.left) (U.right ⟶ V.right)))
  let := a.cstar
  let b := LinearTensorProduct.IsBilinear.tensor (k := ℂ) (C := C)
  obtain ⟨G,t,h⟩ := SemisimpleDagger.model b.lift a.semisimpleDagger
  refine ⟨fun X Y => G.obj ⟨X,Y⟩, fun X Y => t.app ⟨X,Y⟩, ?_⟩
  intro X Y X' Y' f g
  let v := LinearTensorProduct.pure (X := (⟨X,Y⟩ : LinearTensorProduct ℂ C C))
    (Y := ⟨X',Y'⟩) f g
  have p := t.hom.naturality v
  have q := t.hom.naturality (dagger v)
  rw [h v] at q
  rw [show b.lift.map v = f ⊗ₘ g from b.lift_tmul (X := ⟨X,Y⟩) (Y := ⟨X',Y'⟩) f g] at p
  rw [show b.lift.map (dagger v) = dagger f ⊗ₘ dagger g from b.lift_tmul (X := ⟨X',Y'⟩) (Y := ⟨X,Y⟩) (dagger f) (dagger g)] at q
  have r := congrArg dagger q
  rw [DaggerCategory.dagger_comp,DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger] at r
  change (f ⊗ₘ g) ≫ t.hom.app ⟨X',Y'⟩ ≫ dagger (t.hom.app ⟨X',Y'⟩) =
    t.hom.app ⟨X,Y⟩ ≫ dagger (t.hom.app ⟨X,Y⟩) ≫ dagger (dagger f ⊗ₘ dagger g)
  rw [← Category.assoc,p,Category.assoc,r]

variable [BraidedCategory C]

/-- The adjunction rule for a Gram operator in two arguments. -/
def TensorMetric (m : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y) : Prop :=
  ∀ {X Y X' Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
    (f ⊗ₘ g) ≫ m X' Y' = m X Y ≫ dagger (dagger f ⊗ₘ dagger g)

variable {m : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y}

omit [BraidedCategory C] in
theorem TensorMetric.add {n : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y}
    (h : TensorMetric m) (k : TensorMetric n) : TensorMetric (fun X Y => m X Y + n X Y) := by
  intro X Y X' Y' f g
  rw [Preadditive.comp_add,Preadditive.add_comp,h f g,k f g]

/-- The transported Gram operator obeys the same adjunction rule. -/
theorem TensorMetric.crossing (h : TensorMetric m) :
    TensorMetric (fun X Y => (β_ X Y).hom ≫ m Y X ≫ dagger (β_ X Y).hom) := by
  intro X Y X' Y' f g
  rw [braiding_naturality_assoc,← Category.assoc (g ⊗ₘ f),h g f]
  simp only [Category.assoc,← DaggerCategory.dagger_comp,braiding_naturality]

/-- Balancing gives invariance under the double crossing before averaging. -/
theorem TensorMetric.double (h : TensorMetric m) (r : RibbonStructure C) (X Y : C) :
    (doubleBraiding X Y).hom ≫ m X Y ≫ dagger (doubleBraiding X Y).hom = m X Y := by
  have ht (Z : C) : dagger (r.θ.hom.app Z) = r.θ.inv.app Z := r.twist_unitary Z
  have s : (r.θ.hom.app X ⊗ₘ r.θ.hom.app Y) ≫ m X Y ≫
      dagger (r.θ.hom.app X ⊗ₘ r.θ.hom.app Y) = m X Y := by
    erw [← Category.assoc,h (r.θ.hom.app X) (r.θ.hom.app Y),ht,ht,Category.assoc,← DaggerCategory.dagger_comp,
      tensorHom_comp_tensorHom,Iso.hom_inv_id_app,Iso.hom_inv_id_app,tensorHom_id,id_whiskerRight,
      DaggerCategory.dagger_id,Category.comp_id]
    rfl
  have t : r.θ.hom.app (X ⊗ Y) ≫ m X Y ≫ dagger (r.θ.hom.app (X ⊗ Y)) = m X Y := by
    have e : m X Y ≫ r.θ.hom.app (X ⊗ Y) = r.θ.hom.app (X ⊗ Y) ≫ m X Y :=
      r.θ.hom.naturality _
    erw [ht,← Category.assoc,← e,Category.assoc,Iso.hom_inv_id_app,Category.comp_id]
  rw [r.tensor,DaggerCategory.dagger_comp,Category.assoc,← Category.assoc (m X Y),
    ← Category.assoc (r.θ.hom.app X ⊗ₘ r.θ.hom.app Y),s] at t
  exact t

/-- A single invertible correction to each binary product makes tensoring
compatible with the adjoints and the given crossings isometric. -/
theorem exists_braided_metric (r : RibbonStructure C) :
    ∃ w : ∀ X Y : C, X ⊗ Y ≅ X ⊗ Y,
      TensorMetric (fun X Y => (w X Y).hom ≫ dagger (w X Y).hom) ∧
      ∀ X Y, (β_ X Y).hom ≫ ((w Y X).hom ≫ dagger (w Y X).hom) ≫ dagger (β_ X Y).hom =
        (w X Y).hom ≫ dagger (w X Y).hom := by
  obtain ⟨M,u,h⟩ := exists_tensor_metric C
  let m (X Y : C) := (u X Y).hom ≫ dagger (u X Y).hom
  have hm : TensorMetric m := by
    intro X Y X' Y' f g
    rw [Category.assoc]
    exact h f g
  let n (X Y : C) := (β_ X Y).hom ≫ m Y X ≫ dagger (β_ X Y).hom
  have split (X Y : C) : ∃ a : X ⊗ Y ≅ X ⊗ Y,
      m X Y + n X Y = a.hom ≫ dagger a.hom := by
    let T : Bool → C := fun b => if b then M X Y else M Y X
    let b : ∀ i, X ⊗ Y ≅ T i
      | true => u X Y
      | false => β_ X Y ≪≫ u Y X
    obtain ⟨a,ha⟩ := gram_factor b
    exact ⟨a,by simpa only [Fintype.sum_bool,b,Iso.trans_hom,DaggerCategory.dagger_comp,
      Category.assoc,m,n] using ha⟩
  choose w hw using split
  refine ⟨w,?_,?_⟩
  · simp_rw [← hw]
    exact hm.add hm.crossing
  intro X Y
  rw [← hw,← hw,Preadditive.add_comp,Preadditive.comp_add,add_comm]
  apply congrArg₂ (· + ·)
  · simpa only [n,doubleBraiding,Iso.trans_hom,DaggerCategory.dagger_comp,Category.assoc]
      using hm.double r X Y
  · simp only [n]

/-- Normalization at the tensor unit. The modulus of the corrected left
unitor commutes with every arrow. Its inverse can therefore correct all
products at once, without upsetting adjoints or braiding. -/
theorem exists_normalized_metric (r : RibbonStructure C) :
    ∃ w : ∀ X Y : C, X ⊗ Y ≅ X ⊗ Y,
      TensorMetric (fun X Y => (w X Y).hom ≫ dagger (w X Y).hom) ∧
      (∀ X Y, (β_ X Y).hom ≫ ((w Y X).hom ≫ dagger (w Y X).hom) ≫ dagger (β_ X Y).hom =
        (w X Y).hom ≫ dagger (w X Y).hom) ∧
      ∀ X, IsUnitaryIso ((λ_ X).symm ≪≫ w (𝟙_ C) X) := by
  obtain ⟨w,h,b⟩ := exists_braided_metric r
  let a (X : C) := (λ_ X).symm ≪≫ w (𝟙_ C) X
  let v (X : C) := modulus (a X)
  have nat {X Y : C} (f : X ⟶ Y) : f ≫ (v Y).inv = (v X).inv ≫ f := by
    rw [Iso.comp_inv_eq,Category.assoc,Iso.eq_inv_comp]
    apply (modulus_positive (a X)).intertwine (modulus_positive (a Y))
    have e := h (𝟙 (𝟙_ C)) f
    simp only [DaggerCategory.dagger_id,id_tensorHom] at e
    simp only [modulus_square,a,Iso.trans_hom,Iso.symm_hom,DaggerCategory.dagger_comp,Category.assoc]
    have eqD := congrArg dagger (leftUnitor_inv_naturality (dagger f))
    simp only [DaggerCategory.dagger_comp,DaggerCategory.dagger_dagger] at eqD
    rw [leftUnitor_inv_naturality_assoc,reassoc_of% e,eqD]
  have adj (X : C) : dagger (v X).inv = (v X).inv := self_adjoint_inv (modulus_positive _).adjoint
  refine ⟨fun X Y => (v (X ⊗ Y)).symm ≪≫ w X Y,?_,?_,?_⟩
  · intro X Y X' Y' f g
    simp only [Iso.trans_hom,Iso.symm_hom,DaggerCategory.dagger_comp,
      adj,Category.assoc]
    rw [reassoc_of% (nat (f ⊗ₘ g)),← nat (dagger (dagger f ⊗ₘ dagger g))]
    simpa only [Category.assoc] using congrArg
      (fun g => (v (X ⊗ Y)).inv ≫ g ≫ (v (X' ⊗ Y')).inv) (h f g)
  · intro X Y
    simp only [Iso.trans_hom,Iso.symm_hom,DaggerCategory.dagger_comp,
      adj,Category.assoc]
    rw [reassoc_of% (nat (β_ X Y).hom),← nat (dagger (β_ X Y).hom)]
    simpa only [Category.assoc] using congrArg
      (fun g => (v (X ⊗ Y)).inv ≫ g ≫ (v (X ⊗ Y)).inv) (b X Y)
  · intro X
    convert phase_unitary (a X) using 1
    apply Iso.ext
    simp only [Iso.trans_hom,Iso.symm_hom,phase,a]
    rw [reassoc_of% (nat (λ_ X).inv)]

end CStarCategory
end CatLib
