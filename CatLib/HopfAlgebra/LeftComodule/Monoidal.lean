/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.LeftComodule.Maps
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Left comodules of arbitrary dimension

The tensor coaction is the existing tensor product over the coopposite
with its coefficients moved to the left. This includes the regular
comodule even if the bialgebra is infinite dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorProduct ComoduleBraiding

universe u

namespace LeftCoaction
variable {k H X Y : Type*} [Field k] [Ring H] [Bialgebra k H]
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]

/-- A tensor product of arbitrary left coactions. -/
def tensor (ρ : LeftCoaction k H X) (σ : LeftCoaction k H Y) :
    LeftCoaction k H (X ⊗[k] Y) := by
  let c : LeftCoaction k H (X ⊗[k] Y) :=
    (ρ.toCoopposite.tensor σ.toCoopposite).ofCoopposite
  have e : c.coact = tensorCoaction ρ.coact σ.coact := by
    refine TensorProduct.ext' fun x y => ?_
    change TensorProduct.comm k (X ⊗[k] Y) H
      (RightCoaction.combine (TensorProduct.comm k H X (ρ.coact x))
        (TensorProduct.comm k H Y (σ.coact y))) = _
    rw [combine_comm, TensorProduct.comm_comm, TensorProduct.comm_comm]
    rfl
  exact ⟨tensorCoaction ρ.coact σ.coact, by rw [← e]; exact c.coassoc, by rw [← e]; exact c.counit⟩

/-- The coalgebra as a left comodule. -/
abbrev regular (k H : Type*) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H] :
    LeftCoaction k H H where
  coact := Coalgebra.comul
  coassoc := Coalgebra.coassoc.symm
  counit := LinearMap.ext fun x => Coalgebra.rTensor_counit_comul x

end LeftCoaction

/-- A module bundled with a left coaction. -/
structure LeftComod (k H : Type u) [Field k] [AddCommGroup H] [Module k H] [Coalgebra k H] where
  carrier : ModuleCat.{u} k
  comodule : LeftCoaction k H carrier

namespace LeftComod
variable {k H : Type u} [Field k]

section
variable [AddCommGroup H] [Module k H] [Coalgebra k H]

instance category : Category (LeftComod k H) where
  Hom P Q := { f : P.carrier →ₗ[k] Q.carrier //
    Q.comodule.coact ∘ₗ f = f.lTensor H ∘ₗ P.comodule.coact }
  id P := ⟨LinearMap.id, by
    rw [LinearMap.lTensor_id, LinearMap.id_comp, LinearMap.comp_id]⟩
  comp {P Q S} f g := ⟨g.1 ∘ₗ f.1, by
    have hf : Q.comodule.coact ∘ₗ f.1 = f.1.lTensor H ∘ₗ P.comodule.coact := f.2
    have hg : S.comodule.coact ∘ₗ g.1 = g.1.lTensor H ∘ₗ Q.comodule.coact := g.2
    change S.comodule.coact ∘ₗ (g.1 ∘ₗ f.1) = (g.1 ∘ₗ f.1).lTensor H ∘ₗ P.comodule.coact
    rw [← LinearMap.comp_assoc, hg, LinearMap.comp_assoc, hf, ← LinearMap.comp_assoc,
      LinearMap.lTensor_comp]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end

variable [Ring H] [Bialgebra k H]

/-- The regular comodule represents matrix coefficient morphisms. -/
abbrev regular (k H : Type u) [Field k] [Ring H] [Bialgebra k H] : LeftComod k H :=
  ⟨ModuleCat.of k H, LeftCoaction.regular k H⟩

/-- An invertible linear map that commutes with the coactions is an isomorphism of comodules. -/
def isoOfLinearEquiv {P Q : LeftComod.{u} k H} (e : P.carrier ≃ₗ[k] Q.carrier)
    (h : Q.comodule.coact ∘ₗ e.toLinearMap = e.toLinearMap.lTensor H ∘ₗ P.comodule.coact) :
    P ≅ Q where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, LinearMap.ext fun y => by
    have hy := congrArg (e.symm.toLinearMap.lTensor H) (LinearMap.congr_fun h (e.symm y))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply,
      ← LinearMap.lTensor_comp_apply, LinearEquiv.symm_comp, LinearMap.lTensor_id,
      LinearMap.id_apply] at hy
    exact hy.symm⟩
  hom_inv_id := Subtype.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Subtype.ext (LinearMap.ext e.apply_symm_apply)

/-- The tensor product of two comodules, with the diagonal coaction. -/
def tensorObj (P Q : LeftComod.{u} k H) : LeftComod.{u} k H :=
  ⟨ModuleCat.of k (P.carrier ⊗[k] Q.carrier), P.comodule.tensor Q.comodule⟩

/-- The comodule `k` with the coaction `1 ↦ 1 ⊗ 1`. -/
def unitObj : LeftComod.{u} k H :=
  ⟨ModuleCat.of k k, (RightCoaction.unit k (Coopposite H)).ofCoopposite⟩

/-- The tensor product of two morphisms. -/
def tensorHom {P P' Q Q' : LeftComod.{u} k H} (f : P ⟶ P') (g : Q ⟶ Q') :
    tensorObj P Q ⟶ tensorObj P' Q' :=
  ⟨TensorProduct.map f.1 g.1, TensorProduct.ext' fun x y => by
    show mulTensor (P'.comodule.coact (f.1 x) ⊗ₜ Q'.comodule.coact (g.1 y)) =
      (TensorProduct.map f.1 g.1).lTensor H
        (mulTensor (P.comodule.coact x ⊗ₜ Q.comodule.coact y))
    rw [mulTensor_natural]
    exact congr_arg₂ (fun u v => mulTensor (u ⊗ₜ[k] v))
      (LinearMap.congr_fun f.2 x) (LinearMap.congr_fun g.2 y)⟩

/-- The associativity isomorphism of modules, as an isomorphism of comodules. -/
def associator (P Q S : LeftComod.{u} k H) :
    tensorObj (tensorObj P Q) S ≅ tensorObj P (tensorObj Q S) :=
  isoOfLinearEquiv (TensorProduct.assoc k P.carrier Q.carrier S.carrier) <|
    TensorProduct.ext_threefold fun x y z => by
      show mulTensor (P.comodule.coact x ⊗ₜ mulTensor (Q.comodule.coact y ⊗ₜ S.comodule.coact z)) =
        (TensorProduct.assoc k P.carrier Q.carrier S.carrier).toLinearMap.lTensor H
          (mulTensor (mulTensor (P.comodule.coact x ⊗ₜ Q.comodule.coact y) ⊗ₜ S.comodule.coact z))
      induction P.comodule.coact x using TensorProduct.inductionOn with
      | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
      | tmul a x =>
        induction Q.comodule.coact y using TensorProduct.inductionOn with
        | add u v hu hv => simp only [add_tmul, tmul_add, map_add, hu, hv]
        | tmul b y =>
          induction S.comodule.coact z using TensorProduct.inductionOn with
          | add u v hu hv => simp only [tmul_add, map_add, hu, hv]
          | tmul c z => simp [mul_assoc]

/-- The left unit isomorphism of modules, as an isomorphism of comodules. -/
def leftUnitor (P : LeftComod.{u} k H) : tensorObj unitObj P ≅ P :=
  isoOfLinearEquiv (TensorProduct.lid k P.carrier) <| TensorProduct.ext' fun (r : k) x => by
    show P.comodule.coact (r • x) = (TensorProduct.lid k P.carrier).toLinearMap.lTensor H
      (mulTensor (((1 : H) ⊗ₜ[k] r) ⊗ₜ P.comodule.coact x))
    rw [map_smul]
    induction P.comodule.coact x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [smul_add, tmul_add, map_add, hu, hv]
    | tmul a y => simp [TensorProduct.tmul_smul]

/-- The right unit isomorphism of modules, as an isomorphism of comodules. -/
def rightUnitor (P : LeftComod.{u} k H) : tensorObj P unitObj ≅ P :=
  isoOfLinearEquiv (TensorProduct.rid k P.carrier) <| TensorProduct.ext' fun x (r : k) => by
    show P.comodule.coact (r • x) = (TensorProduct.rid k P.carrier).toLinearMap.lTensor H
      (mulTensor (P.comodule.coact x ⊗ₜ ((1 : H) ⊗ₜ[k] r)))
    rw [map_smul]
    induction P.comodule.coact x using TensorProduct.inductionOn with
    | add u v hu hv => simp only [smul_add, add_tmul, map_add, hu, hv]
    | tmul a y => simp [TensorProduct.tmul_smul]

/-- The monoidal category of left comodules over a bialgebra `H`: the tensor product over `k`
with the coaction `x ⊗ y ↦ ∑ x₋₁ y₋₁ ⊗ x₀ ⊗ y₀`, the unit `k` with `1 ↦ 1 ⊗ 1` and the
constraints of modules.

See more: egno-tensor-categories p.218
Convention: left comodules, of any dimension, over a bialgebra over a field. -/
instance monoidalCategory : MonoidalCategory (LeftComod.{u} k H) :=
  letI S : MonoidalCategoryStruct (LeftComod.{u} k H) :=
    { tensorObj := tensorObj
      whiskerLeft P _ _ g := tensorHom (𝟙 P) g
      whiskerRight f Q := tensorHom f (𝟙 Q)
      tensorHom := tensorHom
      tensorUnit := unitObj
      associator := associator
      leftUnitor := leftUnitor
      rightUnitor := rightUnitor }
  MonoidalCategory.ofTensorHom
    (id_tensorHom_id := fun _ _ => Subtype.ext (TensorProduct.ext' fun _ _ => rfl))
    (tensorHom_comp_tensorHom := fun _ _ _ _ =>
      Subtype.ext (TensorProduct.ext' fun _ _ => rfl))
    (associator_naturality := fun _ _ _ =>
      Subtype.ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
    (leftUnitor_naturality := fun {P Q} f =>
      Subtype.ext (TensorProduct.ext' fun (r : k) x => (f.1.map_smul r x).symm))
    (rightUnitor_naturality := fun {P Q} f =>
      Subtype.ext (TensorProduct.ext' fun x (r : k) => (f.1.map_smul r x).symm))
    (pentagon := fun _ _ _ _ => Subtype.ext (TensorProduct.ext_fourfold fun _ _ _ _ => rfl))
    (triangle := fun _ _ => Subtype.ext (TensorProduct.ext_threefold fun x (r : k) y =>
      (TensorProduct.smul_tmul r x y).symm))

end LeftComod

end CatLib
