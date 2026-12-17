/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:24:08 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.PentagonRegularity
public import CatLib.FusionCategory.Finiteness.Tensorators

/-! # The regular orbit of a multifusion associator -/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter
open CategoryTheory MonoidalCategory CatLib.Affine
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] (C : Type*) [Category* C] [MultifusionCategory k C]

/-- An associator cochain is determined by the components at simple triples. -/
theorem finite_associatorCochain : Module.Finite k (AssociatorCochain C) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let ss := IsMultifusionCategory.semisimple (k := k) (C := C)
  let F := curriedTensorPrePre (𝟭 C)
  let G := curriedTensorPostPost' (𝟭 C)
  let : F.Additive := ⟨by intros; ext; simp [F]⟩
  have (i : SimpleClass C) : Module.Finite k (F.obj i.rep ⟶ G.obj i.rep) := by
    let : (F.obj i.rep).Additive := ⟨by intros; ext; simp [F]⟩
    let (Y : C) : ((F.obj i.rep).obj Y).Additive :=
      inferInstanceAs (tensorLeft (i.rep ⊗ Y)).Additive
    have (j : SimpleClass C) : Module.Finite k ((F.obj i.rep).obj j.rep ⟶ (G.obj i.rep).obj j.rep) :=
      Semisimple.finite_natural_maps ss _ _ k
    exact Semisimple.finite_natural_maps ss _ _ k
  exact Semisimple.finite_natural_maps ss F G k

namespace TensorGauge

/-- Evaluation of an infinitesimal gauge at a pair of objects. -/
def evalPair (X Y : C) : End (curriedTensor C) →ₗ[k] (X ⊗ Y ⟶ X ⊗ Y) where
  toFun a := (a.asHom.app X).app Y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [IsAlgClosed k] [Module.Finite k (End (curriedTensor C))]

/-- The gauge orbit is regular and its differential is the
Davydov–Yetter coboundary. -/
theorem regular :
    (unitParameters k (End (curriedTensor C))).Regular
      (fun g => cochain g) (fun a => d₂ (𝟭 C) k a.asHom) := by
  have := finite_associatorCochain k C
  refine Parameters.Regular.of_separating
    (W := fun t : C × C × C => ((t.1 ⊗ t.2.1) ⊗ t.2.2 ⟶ t.1 ⊗ (t.2.1 ⊗ t.2.2)))
    (fun t => evalThree k t.1 t.2.1 t.2.2) ?_ ?_
  · intro z hz
    ext X Y Z
    exact hz (X,Y,Z)
  rintro ⟨X,Y,Z⟩
  let E := End (curriedTensor C)
  let P := unitParameters k E
  have h (X Y : C) : P.Regular (fun g => (component g X Y).hom) (fun a => evalPair k C X Y a) :=
    (regular_unit k E).linear (evalPair k C X Y)
  have u (X Y : C) : P.Regular (fun g => (component g X Y).inv) (fun a => -evalPair k C X Y a) := by
    have hi := (regular_inv k E).linear (evalPair k C X Y)
    simp only [map_neg] at hi
    exact hi
  have fixed : P.Regular (fun _ => (α_ X Y Z).hom) (fun _ => 0) := Parameters.regular_const _
  have m := (u (X ⊗ Y) Z).homComp (((u X Y).whiskerRight Z).homComp
    (fixed.homComp (((h Y Z).whiskerLeft X).homComp (h X (Y ⊗ Z)))))
  have e (U V : C) : (component P.base U V).hom = 𝟙 _ := rfl
  have i (U V : C) : (component P.base U V).inv = 𝟙 _ := rfl
  change P.Regular (fun g => (cochain g).atTriple X Y Z)
    (fun a => AssociatorCochain.atTriple (d₂ (𝟭 C) k a.asHom) X Y Z)
  simp only [cochain_apply, d₂_identity]
  convert m using 1
  funext a
  have neg {X Y : C} (f : X ⟶ Y) : (-f) ▷ Z = -(f ▷ Z) := (tensorRight Z).map_neg
  simp [neg, e, i, evalPair, TwoCochain.atTensor, TwoCochain.atPair]
  abel

end TensorGauge
end CatLib.DavydovYetter
