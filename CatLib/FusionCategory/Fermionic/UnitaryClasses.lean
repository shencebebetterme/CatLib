/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 15:18:19 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.UnitaryExistence
public import CatLib.FusionCategory.Fermionic.Zesting.Action

/-! # Marked unitary equivalence classes

Keep the dagger, the positive ribbon, and the marked unitary inclusion.
The comparison of two inclusions is itself unitary. Forgetting this
structure gives a bijection on equivalence classes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A unitary closure with all choices made, including its marking. -/
structure UnitaryClosure (B : SuperWitt.Model ℂ) [CStarCategory B.C] extends Extension B where
  [cstar : CStarCategory X.C]
  [monoidal : UnitaryMonoidalCategory X.C]
  ribbon : RibbonStructure X.C
  unitary : IsUnitaryRibbon ribbon
  modular : ribbon.IsModular ℂ
  inclusion : Unitary.IsUnitary i.F
  twist : ∀ r : RibbonStructure B.C, PositiveRibbon r → ∀ V,
    i.F.map (r.θ.hom.app V) = ribbon.θ.hom.app (i.F.obj V)

namespace UnitaryClosure
attribute [instance] cstar monoidal
variable {B : SuperWitt.Model ℂ} [CStarCategory B.C]

theorem extendsBase (M : UnitaryClosure B) : UnitaryExtends B M.X :=
  ⟨M.cstar,M.monoidal,M.ribbon,M.i,M.unitary,M.modular,M.minimal,M.inclusion,M.twist⟩

theorem of_extends {X : Witt.Model ℂ} (x : UnitaryExtends B X) :
    ∃ M : UnitaryClosure B, M.X = X := by
  obtain ⟨c,u,r,i,hr,m,h,g,t⟩ := x
  exact ⟨⟨⟨X,i,h⟩,r,hr,m,g,t⟩,rfl⟩

/-- Unitary braided equivalence, preserving the chosen ribbon and equipped
with a unitary monoidal comparison over the base. -/
def Equivalent (M N : UnitaryClosure B) : Prop :=
  ∃ e : LinearBraidedEquivalence ℂ M.X.C N.X.C, Unitary.IsUnitary e.equiv.functor ∧
    (∀ V, e.equiv.functor.map (M.ribbon.θ.hom.app V) =
      N.ribbon.θ.hom.app (e.equiv.functor.obj V)) ∧
    ∃ a : M.i.F ⋙ e.equiv.functor ≅ N.i.F, a.hom.IsMonoidal ∧
      ∀ V, IsUnitaryIso (a.app V)

variable [UnitaryMonoidalCategory B.C]

/-- Unitarize a braided equivalence and whisker its comparison by the
marking. Reutter's theorem makes the resulting monoidal isomorphism unitary. -/
theorem equivalent_iff (M N : UnitaryClosure B) :
    M.Equivalent N ↔ M.i.Over N.i := by
  refine ⟨fun ⟨e,_,_,a,ha,_⟩ => ⟨e,a,ha⟩, ?_⟩
  rintro ⟨e,a,ha⟩
  let := UnitaryFusionCategory.ofExisting B.C
  let := UnitaryFusionCategory.ofExisting M.X.C
  let := UnitaryFusionCategory.ofExisting N.X.C
  obtain ⟨G,m,t,g,add,lin,ht,u⟩ := Unitary.braided_equivalence e.equiv.functor
  let b := Functor.isoWhiskerLeft M.i.F t.symm ≪≫ a
  have hb : b.hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (Functor.whiskerLeft M.i.F t.inv ≫ a.hom))
  exact ⟨{ equiv := G.asEquivalence, braided := m, additive := add, linear := lin }, u,
    M.unitary.positive.map_app N.unitary.positive G (Functor.FullyFaithful.ofFullyFaithful G),
    b,hb,Unitary.unitary_comparison (M.inclusion.comp u) N.inclusion b⟩

theorem equivalent_iff_witt (M N : UnitaryClosure B) :
    M.Equivalent N ↔ Witt.classOf M.X = Witt.classOf N.X :=
  (equivalent_iff M N).trans (Extension.over_iff M.minimal N.minimal)

def setoid (B : SuperWitt.Model ℂ) [CStarCategory B.C] [UnitaryMonoidalCategory B.C] :
    Setoid (UnitaryClosure B) where
  r := Equivalent
  iseqv := {
    refl := fun M => (equivalent_iff_witt M M).mpr rfl
    symm := fun {M N} h => (equivalent_iff_witt N M).mpr ((equivalent_iff_witt M N).mp h).symm
    trans := fun {M N P} h g => (equivalent_iff_witt M P).mpr
      (((equivalent_iff_witt M N).mp h).trans ((equivalent_iff_witt N P).mp g)) }

abbrev Classes (B : SuperWitt.Model ℂ) [CStarCategory B.C] [UnitaryMonoidalCategory B.C] :=
  Quotient (setoid B)

def cls (M : UnitaryClosure B) : Classes B := Quotient.mk _ M

theorem cls_eq_iff {M N : UnitaryClosure B} : M.cls = N.cls ↔ M.Equivalent N := Quotient.eq

def forget : Classes B → Extension.Classes B :=
  Quotient.map toExtension (fun M N h => (equivalent_iff M N).mp h)

@[simp] theorem forget_cls (M : UnitaryClosure B) : forget M.cls = M.toExtension.cls := rfl

theorem forget_bijective : Function.Bijective (forget (B := B)) := by
  constructor
  · intro x y
    induction x using Quotient.ind with | _ M => ?_
    induction y using Quotient.ind with | _ N => ?_
    exact fun h => cls_eq_iff.mpr ((equivalent_iff M N).mpr (Extension.cls_eq_iff.mp h))
  · intro x
    obtain ⟨Y,y,h⟩ := (unitary_iff_baseChange B (Extension.witt x)).mpr
      (Extension.baseChange_witt x)
    obtain ⟨M,rfl⟩ := of_extends y
    exact ⟨M.cls,Extension.witt_injective h⟩

variable (B)

/-- A unitary closure with its full marking for each algebraic class. -/
def classesEquiv : Classes B ≃ Extension.Classes B := Equiv.ofBijective forget forget_bijective

theorem card : Nat.card (Classes B) = 16 :=
  (Nat.card_congr (classesEquiv B)).trans (Extension.card B)

/-- Forget the actual dagger and positive ribbon, retaining their existence. -/
def toMarked (M : UnitaryClosure B) : Zest.Marked B :=
  ⟨M.X,M.i,M.minimal,⟨M.cstar,M.monoidal⟩,(unitary_iff.mp M.extendsBase).2.2⟩

theorem nonempty_marked : Nonempty (Zest.Marked B) := by
  obtain ⟨X,x⟩ := exists_unitary_extension B
  obtain ⟨M,_⟩ := of_extends x
  exact ⟨M.toMarked⟩

/-- The quotient used for zesting also classifies actual unitary markings. -/
def markedEquiv : Classes B ≃ Zest.Marked.Classes B :=
  (classesEquiv B).trans (Classical.choice (nonempty_marked B)).classesEquiv.symm

@[simp] theorem markedEquiv_cls (M : UnitaryClosure B) :
    markedEquiv B M.cls = M.toMarked.cls :=
  (Classical.choice (nonempty_marked B)).classesEquiv.symm_apply_apply M.toMarked.cls

theorem card_marked : Nat.card (Zest.Marked.Classes B) = 16 :=
  (Nat.card_congr (markedEquiv B).symm).trans (card B)

theorem card_zesting_orbits : Nat.card (Zest.Marked.Orbits B) = 2 := by
  obtain ⟨M⟩ := nonempty_marked B
  exact M.card_orbits

end UnitaryClosure
end CatLib.Fermionic
