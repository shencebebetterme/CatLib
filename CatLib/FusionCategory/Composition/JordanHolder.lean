/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:15:41 +08:00
-/
module

public import CatLib.FusionCategory.Composition.Diamond
public import CatLib.FusionCategory.Composition.Extension
public import CatLib.FusionCategory.Center.Morita

/-! # Jordan–Hölder for weakly group-theoretical fusion categories -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  neutralCarriersFusion ClosedSimpleClasses.fusionCategory Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 90000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
  [Category.{u} D] [FusionCategory k D]
  {G : Type u} [Group G] [Fintype G]

/-- A series indexed by its factors, in order from the given category
down to Vec. Every intermediate vertex is again a fusion category.
The endpoint condition says its center has dimension one, equivalently
the category itself has dimension one. -/
inductive Composition (k : Type u) [Field k] [IsAlgClosed k] [CharZero k] :
    ∀ (C : Type (u+1)) [Category.{u} C] [FusionCategory k C], List Factor.{u} → Prop where
  | vec {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
      (h : fusionGlobalFPDim (C := Center C) k = 1) : Composition k C []
  | cons {C D : Type (u+1)} [Category.{u} C] [FusionCategory k C]
      [Category.{u} D] [FusionCategory k D] {a s}
      (edge : Step (Witt.center k C) a (Witt.center k D))
      (tail : Composition k D s) : Composition k C (a :: s)

variable {s t : List Factor.{u}}

theorem Composition.path (p : Composition k C s) :
    Path Step (Witt.center k C) (s : Multiset Factor) := by
  induction p with
  | @vec B _ _ h => exact .stop (terminal (X := Witt.center k B) h)
  | cons edge _ ih => exact .step edge ih

/-- Natale, Theorem 4.4. The groups agree up to permutation and group isomorphism. -/
theorem Composition.unique (p : Composition k C s) (q : Composition k C t) :
    List.Perm s t := Multiset.coe_eq_coe.mp (jordan_holder p.path q.path)

theorem Composition.length (p : Composition k C s) (q : Composition k C t) :
    s.length = t.length := (p.unique q).length_eq

theorem Composition.transfer (p : Composition k C s) (e : HaveEquivalentCenters k C D) :
    Composition k D s := by
  obtain ⟨E⟩ := e.nonempty_linearBraidedEquivalence
  cases p with
  | vec h => exact .vec ((fusionGlobalFPDim_equivalence k E.equiv).symm.trans h)
  | cons edge tail => exact .cons (edge.transfer (Z := Witt.center k D) E) tail

theorem Composition.morita (p : Composition k C s) (q : Composition k D t)
    (e : AreCategoricallyMoritaEquivalent.{u+1,u} k C D) : List.Perm s t :=
  (p.transfer e.equivalentCenters).unique q

theorem exists_nilpotent (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [Fintype (SimpleClass C)]
    (nil : IsNilpotentFusion C) : ∃ s, Composition k C s := by
  induction hn : Fintype.card (SimpleClass C) using Nat.strong_induction_on generalizing C with
  | h n ih =>
    rcases PerfectFusion.grading_or_trivial k nil with one | ⟨G,_,_,_,δ,f⟩
    · exact ⟨[],.vec (by rw [globalFPDim_center,one,one_pow])⟩
    obtain ⟨L,_,_,_,γ,hf⟩ := simple_grading δ f
    let := SimpleClass.fintype k (γ.Component 1)
    have small : Fintype.card (SimpleClass (γ.Component 1)) < n := by
      rw [← hn,Fintype.card_congr (γ.componentSimpleEquiv 1)]
      apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
      obtain ⟨g,hg⟩ := exists_ne (1 : L)
      obtain ⟨i,hi⟩ := hf g
      intro surj
      obtain ⟨x,rfl⟩ := surj i
      exact hg (hi.symm.trans x.property)
    let e : γ.neutralClasses.Category ≌ γ.Component 1 := CategoryTheory.Equivalence.refl
    let : e.functor.Monoidal := inferInstanceAs (𝟭 (γ.Component 1)).Monoidal
    let : e.functor.Linear k := inferInstanceAs ((𝟭 (γ.Component 1)).Linear k)
    have sub := IsNilpotentFusion.of_equivalence (k := k) (P := γ.neutralClasses.Category)
      (C := γ.Component 1) (γ.neutralClasses.nilpotent_subcategory nil) e
    obtain ⟨s,p⟩ := ih _ (C := γ.Component 1) small sub rfl
    exact ⟨factor L :: s,.cons (extension γ hf) p⟩

theorem exists_composition (weak : IsWeaklyGroupTheoreticalFusion k C) :
    ∃ s, Composition k C s := by
  obtain ⟨N,nil,m⟩ := weak
  let := SimpleClass.fintype k N.carrier
  obtain ⟨s,p⟩ := exists_nilpotent k nil
  exact ⟨s,p.transfer m.symm⟩

end CatLib.FusionSeries
