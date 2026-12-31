/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:56:40 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.TraceCriterion

/-! # Finite image on the free pair and every iterate

Cusp powers propagate to all positive iterates. The arithmetic models
for different iterates need not be given by equal choices of lifts.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open IsLocalRing Module External.Companion Filter Topology
open External.Companion.Specialization External.Companion.Specialization.Mixed
open External.Companion.Specialization.Mixed.Line
variable {p ℓ : ℕ} [Fact ℓ.Prime] {k : Type} [Field k] [Finite k]
open Growth
variable {P : Type} [Group P] {F : P →* P} {j : Binary.Words →* P}
    {α : FreePair →* FreePair}

theorem Raises.iterate {q : ℕ} {x : P} (a : Raises F q x) (n : ℕ) :
    Raises (Pencil.power F n) (q^n) x := by
  obtain ⟨h,e⟩ := a
  induction n with
  | zero => exact ⟨1,by simp [Pencil.power]⟩
  | succ n ih =>
    obtain ⟨b,t⟩ := ih
    refine ⟨F b * h,?_⟩
    rw [Pencil.power_succ,t,map_mul,map_mul,map_inv,map_pow,e,conj_pow,← pow_mul,pow_succ']
    group

theorem CuspPowers.iterate (a : CuspPowers j F) {n : ℕ} (h : 0 < n) :
    CuspPowers j (Pencil.power F n) := by
  obtain ⟨q,p,x,y,z⟩ := a
  exact ⟨q^n,one_lt_pow₀ p h.ne',x.iterate n,y.iterate n,z.iterate n⟩

abbrev cuspMap (p : ℕ) : Binary.Words →* primeToGroup FreePair p :=
  (primeToMap FreePair p).comp (incl Binary.Words)

theorem cuspMap_dense : DenseRange (cuspMap p) :=
  primeToMap_surjective.denseRange.comp (incl_dense _) primeToMap_continuous

/-- The positive-characteristic action only needs to be identified on
the maximal prime-to-residue-characteristic quotient at this stage. -/
structure ArithmeticLine (p : ℕ) (α : FreePair →* FreePair) where
  F : primeToGroup FreePair p →* primeToGroup FreePair p
  intertwines : ∀ g, primeToMap FreePair p (α g) = F (primeToMap FreePair p g)
  action : LineAction p (primeToGroup FreePair p) F

variable {n : ℕ}

def ArithmeticLine.onPower (a : ArithmeticLine p α)
    (b : ArithmeticLine p (Pencil.power α n)) :
    LineAction p (primeToGroup FreePair p) (Pencil.power a.F n) := by
  have e : b.F = Pencil.power a.F n := by
    ext g
    obtain ⟨x,rfl⟩ := primeToMap_surjective g
    rw [← b.intertwines,Pencil.power_iterate,Pencil.power_iterate]
    exact (show Semiconj _ _ _ from a.intertwines).iterate_right n x
  rw [← e]
  exact b.action

theorem SimpleTrace.fixed_pair (h : SimpleTrace ℓ p) (hp : p.Prime) (o : Surjective α)
    (a : ArithmeticLine p α) (c : CuspPowers (cuspMap p) a.F)
    (r : ∀ n : ℕ, 0 < n → Nonempty (ArithmeticLine p (Pencil.power α n))) :
    ∀ n : ℕ, 0 < n → FixedFinite ℓ p (Pencil.power α n) := by
  have s : Surjective a.F := by
    intro g
    obtain ⟨x,rfl⟩ := primeToMap_surjective g
    obtain ⟨y,rfl⟩ := o x
    exact ⟨_,(a.intertwines y).symm⟩
  intro n hn
  have t : Semiconj (primeToMap FreePair p) α a.F := a.intertwines
  refine fixed_of_comparison (primeToMap_comparison hp) (σ := Pencil.power a.F n)
    (fun g => by rw [Pencil.power_iterate,Pencil.power_iterate]; exact t.iterate_right n g) ?_
  apply h.fixed (primeToGroup_away hp) cuspMap_dense _ (c.iterate hn)
  · intro m hm
    have e : Pencil.power (Pencil.power a.F n) m = Pencil.power a.F (n*m) := by
      have f : ⇑(Pencil.power a.F n) = a.F^[n] := funext (Pencil.power_iterate _ _)
      exact MonoidHom.ext fun g => by
        rw [Pencil.power_iterate,Pencil.power_iterate,f,Function.iterate_mul]
    rw [e]
    exact ⟨a.onPower (r _ (Nat.mul_pos hn hm)).some⟩
  · intro g
    obtain ⟨x,e⟩ := s.iterate n g
    exact ⟨x,(Pencil.power_iterate _ _ _).trans e⟩

end CatLib.Frobenius.Deformation
