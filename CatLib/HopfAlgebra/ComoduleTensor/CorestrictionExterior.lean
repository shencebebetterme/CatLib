/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:33:07 +08:00
-/
module

public import CatLib.HopfAlgebra.ComoduleTensor.FiniteStages
public import CatLib.HopfAlgebra.ComoduleTensor.Exterior

/-! # Corestriction and the exterior product

For a pair of subcoalgebras the exterior product commutes with their
inclusions. This identifies the exterior product on each finite stage
with the restriction of the global bifunctor.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory TensorProduct RightCoaction
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable {k A B C D : Type u} [Field k]
  [AddCommGroup A] [Module k A] [Coalgebra k A] [AddCommGroup B] [Module k B] [Coalgebra k B]
  [AddCommGroup C] [Module k C] [Coalgebra k C] [AddCommGroup D] [Module k D] [Coalgebra k D]

namespace RightCoaction

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

lemma corestrict_comp {f : A →ₗc[k] B} {g : B →ₗc[k] C} {h : A →ₗc[k] C}
    (e : ∀ x, g (f x) = h x) (ρ : RightCoaction k A V) :
    IsColinear ((ρ.corestrict f).corestrict g) (ρ.corestrict h)
      (LinearEquiv.refl k V).toLinearMap := by
  intro v
  have eq : g.toLinearMap ∘ₗ f.toLinearMap = h.toLinearMap := LinearMap.ext e
  simp only [corestrict, LinearEquiv.refl_toLinearMap, LinearMap.rTensor_id,
    LinearMap.id_apply, LinearMap.comp_apply, ← LinearMap.lTensor_comp_apply, eq]

variable (f : A →ₗc[k] C) (g : B →ₗc[k] D)

lemma corestrict_interleave (z : V ⊗[k] A) (t : W ⊗[k] B) :
    (Coalgebra.TensorProduct.map f g).toLinearMap.lTensor _ (interleave z t) =
      interleave (f.toLinearMap.lTensor V z) (g.toLinearMap.lTensor W t) := by
  induction z with
  | tmul x a => induction t <;> simp_all
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, hz, hw]

lemma corestrict_exterior (ρ : RightCoaction k A V) (σ : RightCoaction k B W) :
    IsColinear ((ρ.corestrict f).exterior (σ.corestrict g))
      ((ρ.exterior σ).corestrict (Coalgebra.TensorProduct.map f g))
      (LinearEquiv.refl k (V ⊗[k] W)).toLinearMap := by
  intro z
  simp only [LinearEquiv.refl_toLinearMap, LinearMap.rTensor_id, LinearMap.id_apply]
  induction z with
  | tmul x y => exact (corestrict_interleave f g (ρ.coact x) (σ.coact y)).symm
  | add z w hz hw => simp [hz, hw]

end RightCoaction

namespace FiniteRightComodule

def colinearIso {X Y : FiniteRightComodule k A} {e : X.obj ≃ₗ[k] Y.obj}
    (h : IsColinear X.coaction Y.coaction e.toLinearMap) : X ≅ Y :=
  isoMk e h

/-- Composing changes of coefficients. -/
def corestrictCompIso {f : A →ₗc[k] B} {g : B →ₗc[k] C} {h : A →ₗc[k] C}
    (e : ∀ x, g (f x) = h x) (X : FiniteRightComodule k A) :
    (corestrict g).obj ((corestrict f).obj X) ≅ (corestrict h).obj X :=
  colinearIso <|
    (corestrictEquiv_colinear g ((corestrict f).obj X)).trans <|
      ((corestrictEquiv_colinear f X).corestrict g).trans <|
      (RightCoaction.corestrict_comp e X.coaction).trans <|
      (corestrictEquiv_colinear h X).symm

theorem corestrict_essImage_le {f : A →ₗc[k] B} {g : B →ₗc[k] C} {h : A →ₗc[k] C}
    (e : ∀ x, g (f x) = h x) : (corestrict h).essImage ≤ (corestrict g).essImage := by
  rintro _ ⟨X,⟨i⟩⟩
  exact ⟨(corestrict f).obj X, ⟨corestrictCompIso e X ≪≫ i⟩⟩

theorem exteriorEquiv_colinear (X : FiniteRightComodule k A) (Y : FiniteRightComodule k B) :
    IsColinear (exterior X Y).coaction (X.coaction.exterior Y.coaction)
      (exteriorEquiv X Y).toLinearMap := underlying_colinear _

variable (f : A →ₗc[k] C) (g : B →ₗc[k] D)

set_option maxHeartbeats 750000 in
/-- Corestricting each factor or their tensor product gives the same coaction. -/
def corestrictExteriorIso (X : FiniteRightComodule k A) (Y : FiniteRightComodule k B) :
    exterior ((corestrict f).obj X) ((corestrict g).obj Y) ≅
      (corestrict (Coalgebra.TensorProduct.map f g)).obj (exterior X Y) := by
  let p := Coalgebra.TensorProduct.map f g
  have h : IsColinear
      (((corestrict f).obj X).coaction.exterior ((corestrict g).obj Y).coaction)
      ((X.coaction.corestrict f).exterior (Y.coaction.corestrict g))
      (TensorProduct.congr (corestrictEquiv f X) (corestrictEquiv g Y)).toLinearMap :=
    (corestrictEquiv_colinear f X).exterior (corestrictEquiv_colinear g Y)
  exact colinearIso <| (exteriorEquiv_colinear _ _).trans <| h.trans <|
    (RightCoaction.corestrict_exterior f g X.coaction Y.coaction).trans <|
    ((exteriorEquiv_colinear X Y).symm.corestrict p).trans <|
    (corestrictEquiv_colinear p (exterior X Y)).symm

set_option maxHeartbeats 750000 in
/-- The external product commutes with a change of coefficients in both variables. -/
def corestrictExterior :
    (corestrict f).prod (corestrict g) ⋙ exteriorFunctor k C D ≅
      exteriorFunctor k A B ⋙ corestrict (Coalgebra.TensorProduct.map f g) :=
  NatIso.ofComponents (fun Z => corestrictExteriorIso f g Z.1 Z.2) (by
    intro X Y q
    apply hom_ext
    intro z
    let x := exteriorEquiv ((corestrict f).obj X.1) ((corestrict g).obj X.2) z
    change TensorProduct.map (corestrictEquiv f Y.1).toLinearMap (corestrictEquiv g Y.2).toLinearMap
        (TensorProduct.map (linear ((corestrict f).map q.1)) (linear ((corestrict g).map q.2)) x) =
      TensorProduct.map (linear q.1) (linear q.2)
        (TensorProduct.map (corestrictEquiv f X.1).toLinearMap (corestrictEquiv g X.2).toLinearMap x)
    rw [TensorProduct.map_map, TensorProduct.map_map]
    rfl)

end FiniteRightComodule
end CatLib
