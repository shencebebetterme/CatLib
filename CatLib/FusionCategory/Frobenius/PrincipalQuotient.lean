/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:41:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.InfiniteQuotient

/-! # The principal ideal in a graded quotient

If no right multiple of a homogeneous generator fills its entire degree,
taking the cokernel of multiplication in each degree produces a new
quotient nonzero everywhere. Maximality of the original kernel forces
the generator to be zero. Once one degree is filled, associativity and
epic products fill all higher degrees.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory BraidedCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace GradedColumn
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {Q : ℕ → C} {Y : C} {d : ℕ} (P : Algebra Q) (f : Y ⟶ Q d)

/-- The generator of the degree-`n` component of the right ideal of `f`. -/
def principal (n : ℕ) : Y ⊗ Q (n-d) ⟶ Q n :=
  if h : d ≤ n then times P f (n-d) ≫ eqToHom (congrArg Q (Nat.add_sub_of_le h)) else 0

@[reassoc]
theorem principal_at (r n : ℕ) (e : d+r=n) :
    Y ◁ eqToHom (congrArg Q (show r = n-d by omega)) ≫ principal P f n =
      times P f r ≫ eqToHom (congrArg Q e) := by
  rw [principal, dite_eq_left (show d ≤ n by omega)]
  have aux (l : ℕ) (hl : r=l) :
      Y ◁ eqToHom (congrArg Q hl) ≫ times P f l ≫ eqToHom (congrArg Q (show d+l=n by omega)) =
        times P f r ≫ eqToHom (congrArg Q e) := by
    subst l
    simp
  exact aux (n-d) (by omega)

theorem times_cokernel (r n : ℕ) (e : d+r=n) :
    times P f r ≫ eqToHom (congrArg Q e) ≫ cokernel.π (principal P f n) = 0 := by
  rw [← principal_at_assoc P f r n e, cokernel.condition, comp_zero]

theorem principal_nonzero (hq : ∀ n, ¬ IsZero (Q n)) (bad : ∀ r, ¬ Epi (times P f r)) (n : ℕ) :
    ¬ IsZero (cokernel (principal P f n)) := by
  intro h
  have ep : Epi (principal P f n) := Abelian.epi_of_cokernel_π_eq_zero _ (h.eq_zero_of_tgt _)
  by_cases hd : d ≤ n
  · apply bad (n-d)
    have e : Epi (principal P f n ≫ eqToHom (congrArg Q (Nat.add_sub_of_le hd).symm)) :=
      inferInstance
    rwa [principal, dite_eq_left hd, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at e
  · exact hq n (IsZero.of_epi_eq_zero (principal P f n) (by rw [principal, dite_eq_right hd]))

theorem principal_right (a b : ℕ) :
    principal P f a ▷ Q b ≫ P.mul a b ≫ cokernel.π (principal P f (a+b)) = 0 := by
  by_cases hd : d ≤ a
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hd
    apply (cancel_epi ((Y ◁ eqToHom (congrArg Q (show r = d+r-d by omega))) ▷ Q b)).mp
    rw [← comp_whiskerRight_assoc, principal_at P f r (d+r) rfl, eqToHom_refl,
      Category.comp_id, comp_zero]
    have e := (reassoc_of% (times_assoc P f r b))
      (eqToHom (congrArg Q (Nat.add_assoc d r b).symm) ≫ cokernel.π (principal P f (d+r+b)))
    rw [times_cokernel P f (r+b) _ (Nat.add_assoc d r b).symm, comp_zero, comp_zero,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at e
    rw [times, Category.assoc] at e
    exact e
  · simp [principal, hd]

def principalFactor (hq : ∀ n, ¬ IsZero (Q n)) (bad : ∀ r, ¬ Epi (times P f r)) : Factor P where
  obj n := cokernel (principal P f n)
  q n := cokernel.π (principal P f n)
  nonzero := principal_nonzero P f hq bad
  right := by
    intro a b W z hz
    let := FusionCategory.projective ℂ W
    let k := kernel.lift (cokernel.π (principal P f a)) z hz
    let g := Projective.factorThru k (Abelian.factorThruImage (principal P f a))
    have e : g ≫ principal P f a = z := by
      rw [← Abelian.image.fac (principal P f a), ← Category.assoc,
        show g ≫ Abelian.factorThruImage _ = k from Projective.factorThru_comp ..]
      exact kernel.lift_ι _ _ _
    rw [← e, comp_whiskerRight, Category.assoc, principal_right, comp_zero]

theorem epi_times_add (epi : ∀ a b, Epi (P.mul a b)) (r : ℕ) (hr : Epi (times P f r)) (s : ℕ) :
    Epi (times P f (r+s)) := by
  let := FusionCategory.projective ℂ (Q (d+r))
  let : IsSplitEpi (times P f r) := IsSplitEpi.mk'
    ⟨Projective.factorThru (𝟙 _) _, Projective.factorThru_comp ..⟩
  have : Epi (times P f r ▷ Q s) :=
    inferInstanceAs (Epi ((tensorRight (Q s)).map (times P f r)))
  have : Epi (times P (times P f r) s) := by
    change Epi (times P f r ▷ Q s ≫ P.mul (d+r) s)
    infer_instance
  apply epi_of_epi_fac (f := (α_ Y (Q r) (Q s)).hom ≫ Y ◁ P.mul r s)
    (h := times P (times P f r) s ≫ eqToHom (congrArg Q (Nat.add_assoc d r s)))
  rw [Category.assoc, times_assoc]

/-- Maximality among kernels with infinite quotient implies the tail generation hypothesis. -/
theorem Factor.generates {P : Algebra Q} (F : Factor P) (hF : IsMax F)
    (η : 𝟙_ C ⟶ Q 0) (unit : ∀ a, Q a ◁ η ≫ P.mul a 0 = (ρ_ _).hom)
    (epi : ∀ a b, Epi (P.mul a b)) : GeneratesTails F.algebra := by
  intro Y d f hf
  have ex : ∃ r, Epi (times F.algebra f r) := by
    by_contra! bad
    let G := principalFactor F.algebra f F.nonzero bad
    have : Mono (G.q (d+0)) := F.mono_of_maximal hF G _
    have hz : times F.algebra f 0 = 0 := by
      apply (cancel_mono (G.q (d+0))).mp
      rw [zero_comp]
      have e := times_cokernel F.algebra f 0 _ rfl
      rw [eqToHom_refl, Category.id_comp] at e
      exact e
    apply hf
    apply (cancel_epi (ρ_ Y).hom).mp
    rw [← rightUnitor_naturality, ← F.right_unit η unit, ← whisker_exchange_assoc, comp_zero]
    exact (congrArg (fun g => Y ◁ (η ≫ F.q 0) ≫ g) hz).trans comp_zero
  obtain ⟨r, hr⟩ := ex
  refine ⟨r, fun n hn => ?_⟩
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact epi_times_add F.algebra f (F.epi_mul epi) r hr s

/-- For a right-unital graded braided commutative algebra with epic products,
failure to contain any positive-degree invariant forces a vanishing degree. -/
theorem exists_zero_of_no_invariants (η : 𝟙_ C ⟶ Q 0)
    (unit : ∀ a, Q a ◁ η ≫ P.mul a 0 = (ρ_ _).hom)
    (epi : ∀ a b, Epi (P.mul a b))
    (no : ∀ n, 0 < n → ∀ g : 𝟙_ C ⟶ Q n, g = 0)
    (lemma22 : FiniteInvariantProperty C) : ∃ n, IsZero (Q n) := by
  by_contra! hq
  obtain ⟨F,hF⟩ := Factor.exists_max P hq
  obtain ⟨n,g,hn,nz⟩ := invariant_of_quotient F.algebra F.q F.epi F.nonzero
    (F.generates hF η unit epi) (F.epi_mul epi) lemma22
  exact nz (no n hn g)

end GradedColumn

end CatLib.Frobenius
