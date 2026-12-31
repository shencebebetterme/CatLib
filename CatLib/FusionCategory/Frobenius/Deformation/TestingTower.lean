/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:26:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.UniversalSections
public import CatLib.FusionCategory.Frobenius.Deformation.LineCriterion

/-! # Simultaneous arithmetic tests from three-point finiteness

The hypothesis below is used only for the statements about arbitrary
semisimple local systems. The diagonal coefficients of the divisibility
argument admit a direct weighted proof.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Axes Module groupCohomology Growth Growth.Association Growth.Association.Move Growth.Torus
open Sphere Hodge Hodge.Weighted External External.Companion External.Companion.Weights
variable {r n : ℕ} {G V W D : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [Fintype D]
    {ρ : Representation ℂ G V} {A : Representation ℂ (Ordered r n) V}
    {B : Representation ℂ (Ordered r n) W}
    {μ : Hodge.Weighted.Weights (Ordered r 4)} {Q : Packets n}
variable {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {f : FreePair}
    {J : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}

abbrev ArithmeticInput := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℕ → Prop

def Unbounded (T : ArithmeticInput) : Prop :=
  ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], 2 < ℓ → ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ T ℓ p

/-- The specialization data used in the ordered tests. A common word
controls the tower and every positive iterate admits the arithmetic test
on the same three-punctured line. -/
def TowerFor (r : ℕ) (T : ArithmeticInput) : Prop :=
  ∃ J : ∀ n : ℕ, 0 < n → Pencil.Chart Growth.first (GroupOf r n),
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ), p.Prime → ℓ ≠ p →
    ∀ U : Set FreePair, IsOpen U → 1 ∈ U →
      ∃ f ∈ U, ∃ α : FreePair →* FreePair, Surjective α ∧
        (T ℓ p → ∀ j : ℕ, 0 < j → FixedFinite ℓ p (Pencil.power α j)) ∧
        ∀ n (hn : 0 < n), ∃ σ : GroupOf r n →ₜ* GroupOf r n, Testing κ p r n (J n hn) f σ ∧
          (J n hn).Compatible α σ.toMonoidHom

def TestTower (r : ℕ) : Prop := TowerFor r (fun ℓ _ p => LineFiniteness ℓ p)

/-- Only the three-punctured line over arbitrarily large residue
characteristics is needed in the de Jong finite-image input. -/
def ThreePointFiniteness : Prop :=
  ∀ ℓ : ℕ, ∀ [Fact ℓ.Prime], 2 < ℓ → ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ ThreePointFinite ℓ p

theorem TestTower.uniform (t : TestTower r) : UniformOrdered r := by
  obtain ⟨D,a⟩ := t
  refine ⟨D,fun ℓ _ κ p hp ne U o e => ?_⟩
  obtain ⟨f,b,_,_,_,c⟩ := a ℓ κ p hp ne U o e
  exact ⟨f,b,fun n hn => ⟨_,(c n hn).choose_spec.1⟩⟩

theorem TowerFor.ordered {T : ArithmeticInput} (t : TowerFor r T) (h : Unbounded T) (hn : 0 < n) :
    ArithmeticOrdered r n := by
  obtain ⟨D,a⟩ := t
  intro ℓ _ pos κ E _ _ _ _ q N
  obtain ⟨p,hp,b,z⟩ := h ℓ pos (max N (max ℓ (Nat.card (Equiv.Perm (D n hn).Sheets))))
  obtain ⟨W,sub,op,one⟩ := mem_nhds_iff.mp (close_splits q)
  obtain ⟨f,v,α,s,u,c⟩ := a ℓ κ p hp (by omega) W op one
  obtain ⟨σ,k,d⟩ := c n hn
  obtain ⟨δ,y⟩ := Move.aligned (c 4 (by decide)).choose_spec.1
  have good : (D n hn).GoodPrime p := ⟨hp,by omega⟩
  exact ⟨p,D n hn,f,σ,δ,by omega,by omega,good,k,y,finite_of_chart good d s (u z),
    k.fixes_quotient q (sub v)⟩

theorem TestTower.ordered (t : TestTower r) (h : ThreePointFiniteness) (hn : 0 < n) :
    ArithmeticOrdered r n := by
  apply TowerFor.ordered t _ hn
  intro ℓ _ a N
  obtain ⟨p,hp,b,u⟩ := h ℓ a N
  exact ⟨p,hp,b,u.line⟩

theorem TestTower.all (t : TestTower r) (h : ThreePointFiniteness) : AllLengths r :=
  fun _ hn => t.ordered h (by omega)

open Disk.Cuts

theorem ordered_of_three_point (tower : ∀ r : ℕ, 0 < r → TestTower r)
    (h : ThreePointFiniteness) : OrderedForms ∧ OrderedBoundary :=
  ⟨fun r hr => ((tower r hr).all h).forms hr,fun n r hr => ((tower r hr).all h).boundary hr n⟩

end CatLib.Frobenius.Deformation
