/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 04:57:32 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.FourEquivalence
public import CatLib.FusionCategory.Fermionic.Torsor
public import CatLib.FusionCategory.Fermionic.UnitarySixteen
public import CatLib.FusionCategory.Center.LagrangianRank

/-! # Ribbon equivalence and the sixteen modular closures of sVec -/
@[expose] public section
noncomputable section
namespace CatLib.Fermionic
open CategoryTheory MonoidalCategory Limits FusionCenter Witt
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {B : SuperWitt.Model ℂ} {X Y Z : Witt.Model ℂ}


/-- The equivalence respects any choice of positive ribbon.
With unitary realizations it can also be taken unitary. -/
def RibbonEquivalent (X Y : Witt.Model ℂ) : Prop :=
  ∃ e : LinearBraidedEquivalence ℂ X.C Y.C,
    ∀ (r : RibbonStructure X.C) (s : RibbonStructure Y.C),
      PositiveRibbon r → PositiveRibbon s → ∀ V,
        e.equiv.functor.map (r.θ.hom.app V) = s.θ.hom.app (e.equiv.functor.obj V)

theorem RibbonEquivalent.unitary [CStarCategory X.C] [UnitaryMonoidalCategory X.C]
    [CStarCategory Y.C] [UnitaryMonoidalCategory Y.C] (h : RibbonEquivalent X Y) :
    ∃ e : LinearBraidedEquivalence ℂ X.C Y.C, Unitary.IsUnitary e.equiv.functor ∧
      ∀ (r : RibbonStructure X.C) (s : RibbonStructure Y.C),
        PositiveRibbon r → PositiveRibbon s → ∀ V,
          e.equiv.functor.map (r.θ.hom.app V) = s.θ.hom.app (e.equiv.functor.obj V) := by
  let := UnitaryFusionCategory.ofExisting X.C
  let := UnitaryFusionCategory.ofExisting Y.C
  obtain ⟨E,_⟩ := h
  obtain ⟨G,m,i,t,a,l,_,u⟩ := Unitary.braided_equivalence E.equiv.functor
  exact ⟨{equiv := G.asEquivalence, braided := m, additive := a, linear := l},u,
    fun r s hr hs => hr.map_app hs G (Functor.FullyFaithful.ofFullyFaithful G)⟩

/-- Minimal extensions of the same base are equivalent, respecting all
positive ribbons, precisely when they represent the same Witt class. -/
theorem Extends.ribbon_iff_class (x : Extends B X) (y : Extends B Y) :
    RibbonEquivalent X Y ↔ classOf X = classOf Y := by
  obtain ⟨i,hi⟩ := x
  obtain ⟨j,hj⟩ := y
  constructor
  · rintro ⟨E,_⟩
    exact Witt.of_equivalence E
  · intro h
    obtain ⟨E,_⟩ := (Extension.over_iff hi hj).mpr h
    exact ⟨E,fun _ _ hr hs => hr.map_app hs E.equiv.functor E.equiv.fullyFaithfulFunctor⟩

/-- A complete cycle of Witt lifts classifies the actual ribbon closures. -/
theorem exhausts_of_cycle {U : Fin 16 → Witt.Model ℂ} (u : ∀ i, Extends B (U i))
    {c : WittGroup ℂ} (cycle : ∀ i, classOf (U i) = c + i.val • classOf Ising.model)
    (Y : Witt.Model ℂ) (y : Extends B Y) : ∃! i, RibbonEquivalent Y (U i) := by
  have hc : classOf (U 0) = c := by simpa using cycle 0
  have he := y.baseChange.trans (u 0).baseChange.symm
  rw [hc, SuperWitt.baseChange_eq_iff] at he
  obtain ⟨i,h,uniq⟩ := he
  exact ⟨i,(y.ribbon_iff_class (u i)).mpr (h.trans (cycle i).symm),
    fun j hj => uniq j (((y.ribbon_iff_class (u j)).mp hj).trans (cycle j))⟩

/-- The positive ribbon equivalence classes of all minimal extensions. -/
theorem ribbon_sixteen (B : SuperWitt.Model ℂ) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, Extends B (U i)) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (U i) := by
  obtain ⟨U,u,c,_⟩ := (Extension.origin B).extendsBase.sixteen
  exact ⟨U,u,exhausts_of_cycle u c⟩

/-- One unitary closure suffices to classify all algebraic closures by a
family of genuinely unitary ones. No splitting hypothesis is needed. -/
theorem UnitaryExtends.exhausts [CStarCategory B.C] [UnitaryMonoidalCategory B.C]
    (h : UnitaryExtends B X) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, UnitaryExtends B (U i)) ∧
      ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (U i) := by
  obtain ⟨U,u,c,_⟩ := h.sixteen
  exact ⟨U,u,exhausts_of_cycle (fun i => (unitary_iff.mp (u i)).1) c⟩

theorem ribbon_iff {a b : ℂ} (x : FermionicFour X a) (y : FermionicFour Y b) :
    RibbonEquivalent X Y ↔ a = b := by
  constructor
  · rintro ⟨E,_⟩
    exact (charge_injective x y).mp (Witt.of_equivalence E)
  rintro rfl
  obtain ⟨E⟩ := four_equivalence x y
  exact ⟨E,fun r s hr hs => hr.map_app hs E.equiv.functor E.equiv.fullyFaithfulFunctor⟩

theorem sVec_of_two (d : fusionGlobalFPDim (C := B.C) ℂ = 2) :
    Nonempty (LinearBraidedEquivalence ℂ (SVec ℂ) B.C) := by
  let := FusionImage.isEquivalence_of_globalFPDim ℂ B.base.F B.base.ff
    ((SVec.globalFPDim ℂ).trans d.symm)
  exact ⟨{ equiv := B.base.F.asEquivalence, braided := inferInstanceAs B.base.F.Braided,
           additive := inferInstanceAs B.base.F.Additive, linear := inferInstanceAs (B.base.F.Linear ℂ) }⟩

theorem Extends.phase (x : Extends B X) (d : fusionGlobalFPDim (C := B.C) ℂ = 2) :
    ∃ i : Fin 16, FermionicFour X (Ising.ζ ^ i.val) ∧ classOf X = i.val • classOf Ising.model := by
  obtain ⟨j,h⟩ := x
  have dim : fusionGlobalFPDim (C := X.C) ℂ = 4 := by
    rw [← (SuperWitt.isMinimalExtension_iff j).mp h,d]
    norm_num
  have f : X.HasFermion := ⟨_,(oddLine.map B.base.F).map j.F⟩
  let := SimpleClass.fintype ℂ X.C
  have pu : IsPseudoUnitary X.C := IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral
    ⟨4,by norm_num; exact dim⟩
  obtain ⟨r,hr⟩ := pseudoUnitary_iff_positiveRibbon.mp pu
  obtain ⟨n,hn,e⟩ := Ising.ζ_primitive.eq_pow_of_pow_eq_one (charge_bound (X := X) hr dim f)
  obtain ⟨Y,y,c⟩ := representatives n
  have t := FermionicFour.of_ribbon (X := X) f dim hr e.symm
  exact ⟨⟨n,hn⟩,t,(t.class_eq y).trans c⟩

/-- The targets are indexed by central charge. Each algebraic minimal
extension agrees with exactly one of them up to positive ribbon equivalence. -/
def Sixteen [CStarCategory B.C] [UnitaryMonoidalCategory B.C] (U : Fin 16 → Witt.Model ℂ) : Prop :=
  (∀ i, UnitaryExtends B (U i) ∧ FermionicFour (U i) (Ising.ζ ^ i.val)) ∧
    ∀ Y, Extends B Y → ∃! i, RibbonEquivalent Y (U i)

theorem UnitaryExtends.two [CStarCategory B.C] [UnitaryMonoidalCategory B.C]
    (h : UnitaryExtends B X) (d : fusionGlobalFPDim (C := B.C) ℂ = 2) :
    ∃ U, Sixteen (B := B) U := by
  obtain ⟨n,_,e⟩ := (unitary_iff.mp h).1.phase d
  obtain ⟨T,g,eq⟩ := h.rotate (16 - n.val)
  rw [e,← add_smul,Nat.add_sub_of_le (Nat.le_of_lt n.isLt),period] at eq
  obtain ⟨U,u,c,_⟩ := g.sixteen
  have p (i : Fin 16) : FermionicFour (U i) (Ising.ζ ^ i.val) := by
    obtain ⟨j,t,w⟩ := (unitary_iff.mp (u i)).1.phase d
    have ji : j = i := distinct (w.symm.trans (by rw [c,eq,zero_add]))
    exact ji ▸ t
  exact ⟨U, fun i => ⟨u i,p i⟩, exhausts_of_cycle (fun i => (unitary_iff.mp (u i)).1) c⟩

end CatLib.Fermionic
