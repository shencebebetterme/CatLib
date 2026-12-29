/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:12:10 +08:00
-/
module

public import CatLib.FusionCategory.Witt.GluingTransport
public import CatLib.FusionCategory.Witt.Regroup
public import CatLib.FusionCategory.LagrangianTransport
public import CatLib.FusionCategory.Witt.Uniqueness
public import CatLib.FusionCategory.Deligne.CenterCriterion
public import CatLib.CategoryTheory.Semisimple.FiniteFunctorAdjoint

/-! # Condensing one factor of a braided product

For a product presentation of nondegenerate braided fusion categories,
condensing an algebra in the second factor preserves the presentation.
The first embedding is free induction and the second is base change.
Forgetting the action on a pure tensor gives the original pure tensor
with the second carrier substituted for the second local module.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits LocalModules
open scoped CategoryTheory.Obj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096

universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}
    (p : Product X Y Z)

section
variable (A : Y.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- Condensation of a connected étale algebra in the second factor induces
a product presentation of the local modules in the ambient category. -/
def condenseRight : Product X (Y.condense A h) (Z.condense (p.G.obj A) (h.map p.G p.gg)) := by
  have ha := h.map p.G p.gg
  let := h.1.1
  let := ha.1.1
  let := LocalModules.braidedFusion k A h
  let := (LocalModules.braidedFusion k A h).rigid
  let := LocalModules.braidedFusion k (p.G.obj A) ha
  let := (LocalModules.braidedFusion k (p.G.obj A) ha).rigid
  let := (Semisimple.exact_of_semisimple (IsMultifusionCategory.semisimple k) p.G).2
  have central : ∀ V, Centralizes (p.F.obj V) (p.G.obj A) :=
    (p.centralizer _).mp (p.G.obj_mem_essImage A)
  let F := freeOn p.F (p.G.obj A) central
  let G := LocalModules.map p.G A
  let ff := freeOnFullyFaithful k p.F (p.G.obj A) central p.ff X.nd ha.2
  let gg := mapFullyFaithful p.G A p.gg
  letI : F.Braided := freeOnBraided p.F (p.G.obj A) central
  letI : F.Additive := freeOnAdditive p.F (p.G.obj A) central
  letI : F.Linear k := freeOnLinear k p.F (p.G.obj A) central
  letI : G.Braided := mapBraidedOfPreservesCoequalizers p.G A
  letI : G.Additive := map_additive p.G A
  letI : G.Linear k := map_linear p.G A k
  refine { F := F, G := G, ff := ff, gg := gg, centralizer := ?_ }
  apply FusionImage.centralizer_of_globalFPDim k F ff G gg
    (LocalModules.nondegenerate k (p.G.obj A) ha Z.nd)
  · intro V W
    exact free_centralizes (p.G.obj A) (p.F.obj V) (central V) (G.obj W)
      ((p.centralizer _).mp (p.G.obj_mem_essImage W.obj.A) V)
  · have d : fusionFPDim k (p.G.obj A) = fusionFPDim k A :=
      fusionFPDim_map k p.G (fun V W => (Functor.Monoidal.μIso p.G V W).symm)
        (Functor.Monoidal.εIso p.G).symm A
    rw [LocalModules.globalFPDim k (p.G.obj A) ha Z.nd, LocalModules.globalFPDim k A h Y.nd,
      d, ← p.globalFPDim, mul_div_assoc]

/-- Forgetting the action on a pure tensor in the condensed product cancels
the free copy of the second algebra. -/
def condenseRight_forget (V : X.C) (W : LocalModules A) :
    letI := (h.map p.G p.gg).1.1
    let q := p.condenseRight A h
    (LocalModules.forget (p.G.obj A)).obj (q.F.obj V ⊗ q.G.obj W) ≅
      p.F.obj V ⊗ p.G.obj W.obj.A := by
  let := (h.map p.G p.gg).1.1
  exact (rightModuleMonad (p.G.obj A)).forget.mapIso
    (RightModules.freeTensorIso (p.G.obj A) (p.F.obj V) ((LocalModules.map p.G A).obj W).obj).symm

end

section
variable (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

/-- The corresponding product presentation after condensing the first factor. -/
def condenseLeft : Product (X.condense A h) Y (Z.condense (p.F.obj A) (h.map p.F p.ff)) :=
  (p.swap.condenseRight A h).swap

/-- In a first-factor condensation, forgetting a pure tensor replaces the
first local module by its underlying object. -/
def condenseLeft_forget (V : LocalModules A) (W : Y.C) :
    letI := (h.map p.F p.ff).1.1
    let q := p.condenseLeft A h
    (LocalModules.forget (p.F.obj A)).obj (q.F.obj V ⊗ q.G.obj W) ≅
      p.F.obj V.obj.A ⊗ p.G.obj W := by
  let := (h.map p.F p.ff).1.1
  let q := p.condenseLeft A h
  exact (LocalModules.forget (p.F.obj A)).mapIso (β_ (q.F.obj V) (q.G.obj W)) ≪≫
    p.swap.condenseRight_forget A h W V ≪≫ β_ _ _

end

end CatLib.Witt.Product
