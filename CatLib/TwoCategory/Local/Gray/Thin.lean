/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:48:53 +08:00
-/
module

public import CatLib.TwoCategory.Local.Gray.Identity
public import CatLib.TwoCategory.Gray.Braided.Symmetry

/-! # Locality in locally thin Gray monoids

If each hom category is thin, all parallel 2-cells agree, but a
holonomy isomorphism need not exist. We construct it on the regular
module using the algebra braiding, and on every module in the
sylleptic case. In this setting the forgetful functor on each hom
category is an equivalence. No thinness of the 1-cells is used.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Gray
open CategoryTheory Bicategory
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}

namespace Algebra
variable {A X Y : B} {S : Algebra G A} {b : Braiding G}

/-- The regular module's candidate holonomy is the algebra braiding twice. -/
def Braided.regularLoop (k : S.Braided b) : S.regularRight.Loop b :=
  whiskerLeftIso (b.braid.atPair A A) k.commute ≪≫ k.commute

/-- Contract the double crossing by a syllepsis before acting. -/
def RightModule.syllepticLoop (M : S.RightModule X) (s : Syllepsis b) : M.Loop b :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (s.contraction.cell X A) M.act ≪≫ λ_ _

variable [∀ U V : B, Quiver.IsThin (U ⟶ V)]

/-- In a locally thin Gray monoid, a commutor suffices. -/
def braidedOfThin (n : b.UnitNormalized) (c : S.Commutor b) : S.Braided b where
  norm := n
  commute := c
  over := Iso.ext (Subsingleton.elim _ _)
  under := Iso.ext (Subsingleton.elim _ _)
  unit := Iso.ext (Subsingleton.elim _ _)

/-- In locally thin homs, any trivialization of double braiding on
the action obeys all three holonomy equations. -/
def RightModule.localOfThin (M : S.RightModule X) (k : S.Braided b) (u : M.Loop b) :
    M.Holonomy k where
  hol := u
  tensor := Iso.ext (Subsingleton.elim _ _)
  action := Iso.ext (Subsingleton.elim _ _)
  unit := Iso.ext (Subsingleton.elim _ _)

/-- In particular the regular right module is local. -/
def Braided.regular (k : S.Braided b) : S.regularRight.Holonomy k :=
  S.regularRight.localOfThin k k.regularLoop

/-- With a syllepsis, every right module is local. -/
def RightModule.localOfSyllepsis (M : S.RightModule X) (k : S.Braided b) (s : Syllepsis b) :
    M.Holonomy k := M.localOfThin k (M.syllepticLoop s)

namespace RightModule
variable {M : S.RightModule X} {N : S.RightModule Y} {k : S.Braided b}

instance : Subsingleton (Holonomy M k) where
  allEq h t := (h.compatible_id_iff t).mp (Subsingleton.elim _ _)

/-- Locality amounts exactly to existence of an isomorphism
trivializing the double crossing on the action. -/
theorem holonomy_iff (k : S.Braided b) :
    Nonempty (M.Holonomy k) ↔ Nonempty (M.Loop b) :=
  ⟨fun ⟨h⟩ => ⟨h.hol⟩, fun ⟨u⟩ => ⟨M.localOfThin k u⟩⟩

namespace Holonomy
variable (h : M.Holonomy k) (t : N.Holonomy k)

/-- Every module map between local modules preserves holonomy. -/
theorem compatible_of_thin (F : M.Map N) : h.Compatible t F := Subsingleton.elim _ _

/-- The forgetful functor on hom categories is an equivalence. -/
def forgetEquivalence : h.Map t ≌ M.Map N where
  functor := h.forget t
  inverse := (h.Compatible t).lift (𝟭 _) (fun F => h.compatible_of_thin t F)
  unitIso := NatIso.ofComponents fun _ => Iso.refl _
  counitIso := NatIso.ofComponents fun _ => Iso.refl _

end Holonomy
end RightModule
end Algebra
end CatLib.TwoCategory.Gray
