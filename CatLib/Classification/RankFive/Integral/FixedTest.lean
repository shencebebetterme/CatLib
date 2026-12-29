/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:49:39 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.IntegralCharacter
public import CatLib.Classification.RankFive.Integral.UnrestrictedSieve
public import CatLib.Classification.RankFive.PrimeUnits
public import CatLib.FusionCategory.Grothendieck.TableLabels

/-! # Testing the prime-order fixed-point condition on integral rows

In some candidate tables every invertible fixes every noninvertible,
yet a simple dimension fails to be divisible by the order of the
invertibles. Detect this from the dual products and the dimension vector.
See S. Palcoux, *Grothendieck rings of rank 5*, §7–8, pp. 14–17.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Integral
open CategoryTheory MonoidalCategory ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

def Record.FixedTest (q : Record) (p : ℕ) : Prop :=
  Fintype.card {i : Fin 5 // q.profile.dims i = 1} = p ∧
  (∀ i, q.profile.dims i ≠ 1 → ∀ j, q.profile.dims j = 1 →
    q.rule i (q.flip.atLabel i) j ≠ 0) ∧
  ∃ i, q.profile.dims i ≠ 1 ∧ ¬ p ∣ q.profile.dims i

instance (q : Record) (p : ℕ) : Decidable (q.FixedTest p) := by
  unfold Record.FixedTest
  infer_instance

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {q : Record} (w : Numbered C q)
local notation "I" => SimpleClass C
local notation "P" => invertibles ℂ C

theorem Numbered.line_iff (i : Fin 5) : IsTensorInvertible (w.e i).rep ↔ q.profile.dims i = 1 :=
  tensorInvertible_iff_of_fpDim_nat ℂ _ (w.dims i)

variable [Fintype (SimpleClass C)]
include w in
theorem Numbered.card_units :
    Nat.card (Skeleton C)ˣ = Fintype.card {i : Fin 5 // q.profile.dims i = 1} := by
  let e : {i : Fin 5 // q.profile.dims i = 1} ≃ (P).Label :=
    w.e.subtypeEquiv (fun i => (w.line_iff i).symm)
  exact (pointed_order (C := C)).symm.trans (Fintype.card_congr e.symm)

include w in
theorem Numbered.fixed_violation {p : ℕ} (h : q.FixedTest p) :
    Nat.card (Skeleton C)ˣ = p ∧
    (∀ i : I, ¬ IsTensorInvertible i.rep → (P) ≤ leftStabilizer ℂ i.rep) ∧
    ∃ j : I, ¬ IsTensorInvertible j.rep ∧
      ¬ ∃ n : ℕ, fusionFPDim ℂ j.rep = (p : ℝ) * n := by
  obtain ⟨card,fix,j,ne,nd⟩ := h
  refine ⟨w.card_units.trans card,?_,w.e j,(w.line_iff j).not.mpr ne,?_⟩
  · intro x nx g hg
    obtain ⟨i,rfl⟩ := w.e.surjective x
    obtain ⟨k,rfl⟩ := w.e.surjective g
    have entry := fix i ((w.line_iff i).not.mp nx) k ((w.line_iff k).mp hg)
    refine ⟨hg,(invertible_occurs_dual_iff ℂ hg _).mp ?_⟩
    apply (fusion_occurs_iff ℂ _ _ _).mpr
    change fusionMultiplicity ℂ (w.e i).rep (fusionDualClass ℂ (w.e i)).rep (w.e k).rep ≠ 0
    rw [← (w.laws.simple_labels ℂ w.e w.rule).2]
    change categoryTable ℂ w.e i (q.flip.atLabel i) k ≠ 0
    rw [w.rule]
    exact entry
  · rintro ⟨n,eq⟩
    rw [w.dims] at eq
    exact nd ⟨n,by exact_mod_cast eq⟩

theorem fixed28 : Extra.dim28.record.FixedTest 3 := by decide +kernel
theorem fixed40 : Extra.dim40.record.FixedTest 2 := by decide +kernel
theorem fixed140 : Extra.dim140.record.FixedTest 2 := by decide +kernel
theorem fixed240 : Residual.dim240.record.FixedTest 2 := by decide +kernel
theorem fixed312 : Extra.dim312.record.FixedTest 2 := by decide +kernel

end CatLib.RankFive.Integral
