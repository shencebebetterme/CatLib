/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:04:59 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pivotal.Composition
public import CatLib.TensorCategory.Pivotal.Restriction

/-! # The pivotal structure on the category of loops

The two adjunctions on each endomorphism give two exact pairings. Compatibility
of the pairings under composition supplies the tensor axiom of the pivot,
and the traces on loops are precisely the planar traces.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open CategoryTheory Bicategory FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {B : Type*} [Bicategory B] {X : B} {f g : X ⟶ X}

/-- The two adjunctions `f ⊣ f* ⊣ f` read as pairings for the tensor
product on loops. -/
def Ambi.pairings (a : Ambi f) : Pairings f :=
  ⟨a.star, endPairing a.out, endPairing a.back⟩

variable [RightRigidCategory (X ⟶ X)]

/-- Identifying both pairs of bends leaves the double-dual lift unchanged. -/
theorem Ambi.Comparison.liftIso {a b : Ambi f} (e : a.Comparison b) :
    a.pairings.liftIso = b.pairings.liftIso := by
  apply Iso.ext
  have h := (Frobenius.PivotalTransport.compatible_iff b.pairings a.pairings (𝟙 f)).mp
    ⟨e.iso.hom, by
      change e.iso.hom ▷ f ≫ b.out.counit = a.star ◁ 𝟙 f ≫ a.out.counit
      rw [whiskerLeft_id, Category.id_comp, e.cap], by
      change 𝟙 f ▷ a.star ≫ a.back.counit = f ◁ e.iso.hom ≫ b.back.counit
      rw [id_whiskerRight, Category.id_comp, e.cap']⟩
  erw [Category.id_comp, (doubleDual (X ⟶ X)).map_id, Category.comp_id] at h
  exact h

/-- The pairings of a composite induce the tensor product of the two
double-dual lifts. -/
theorem Ambi.comp_liftIso (a : Ambi f) (b : Ambi g) :
    (a.comp b).pairings.liftIso = (a.pairings.tensor b.pairings).liftIso := by
  apply Iso.ext
  have h := (Frobenius.PivotalTransport.compatible_iff
    (a.pairings.tensor b.pairings) (a.comp b).pairings (𝟙 (f ≫ g))).mp
    ⟨𝟙 _, by
      erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp], by
      erw [MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
        Category.id_comp]⟩
  erw [Category.id_comp, (doubleDual (X ⟶ X)).map_id, Category.comp_id] at h
  exact h

variable {P : Planar B}

/-- Rotation of a coupon `u : f ⟶ g` gives the two cap equations for
naturality of the double-dual lift. -/
theorem Planar.loop_natural (P : Planar B) (u : f ⟶ g) :
    u ≫ (P.dual g).pairings.liftIso.hom =
      (P.dual f).pairings.liftIso.hom ≫ (doubleDual (X ⟶ X)).map u :=
  (Frobenius.PivotalTransport.compatible_iff _ _ _).mp
    ⟨P.mate u, ((P.dual f).cap (P.dual g) u).symm, (P.reverse_cap u).symm⟩

namespace Compatible

/-- Horizontal composition of loops is tensor product. Its planar comparisons
make the natural double-dual lift a pivot for any choice of right duals. -/
def loopPivotal (c : Compatible P) (X : B) [RightRigidCategory (X ⟶ X)] :
    PivotalStructure (X ⟶ X) where
  iso := NatIso.ofComponents (fun f => (P.dual f).pairings.liftIso) (fun u => P.loop_natural u)
  tensor f g := by
    change (P.dual (f ≫ g)).pairings.liftIso.hom = _
    rw [(c.comp f g).liftIso, Ambi.comp_liftIso]
    exact congrArg Iso.hom ((P.dual f).pairings.liftIso_tensor (P.dual g).pairings)

variable (c : Compatible P)

/-- The pivotal trace on loops closes the strand at the source. -/
theorem loopPivotal_left (u : f ⟶ f) :
    (c.loopPivotal X).leftTrace u = (P.dual f).left u :=
  PivotalStructure.leftTrace_pairings (P.dual f).pairings rfl u

/-- The other pivotal trace closes the strand at the target. -/
theorem loopPivotal_right (u : f ⟶ f) :
    (c.loopPivotal X).rightTrace u = (P.dual f).right u :=
  PivotalStructure.rightTrace_pairings (P.dual f).pairings rfl u

/-- Equality of planar closures at `X` is trace sphericity of the induced pivot. -/
theorem loopPivotal_trace_iff :
    (c.loopPivotal X).IsTraceSpherical ↔
      ∀ ⦃f : X ⟶ X⦄ (u : f ⟶ f), (P.dual f).left u = (P.dual f).right u := by
  simp only [PivotalStructure.IsTraceSpherical, c.loopPivotal_left, c.loopPivotal_right]

end Compatible
end CatLib.TwoCategory.StateSum
