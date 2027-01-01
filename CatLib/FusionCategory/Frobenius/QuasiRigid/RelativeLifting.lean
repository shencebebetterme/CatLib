/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:18:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PowerLifting

/-! # Solving relative lifting problems by increasing the prime-to-p exponent
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Images
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {B G Q D : Type} [Group B] [Group G] [Group Q] [Group D] [TopologicalSpace B]
  {p m r : ℕ} {S : Set G} {a : G →* Q}

/-- A discrete image tests all relative extensions with a bounded target order. -/
def GivesThrough (p : ℕ) (B : Type) [Group B] [TopologicalSpace B] (m : ℕ) (a : G →* Q) :
    Prop :=
  ∀ (D : Type) [Group D] [Finite D] (f : G →* D), Surjective f →
    Nat.card D ≤ m → ¬p ∣ Nat.card (a.ker.map f) →
    ∃ g : B →* D, IsOpen (g.ker : Set B) ∧ Surjective g

/-- A single away exponent suffices, even for targets with p-torsion. -/
theorem away_exponent (hp : p.Prime) (m : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ¬p ∣ r ∧ ∀ d, 0 < d → d ≤ m → ¬p ∣ d → d ∣ r := by
  obtain ⟨n,r,away,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Nat.factorial_pos m).ne' p hp.ne_one
  refine ⟨r,Nat.pos_of_ne_zero (fun k => away (k ▸ dvd_zero p)),away,?_⟩
  intro d hd le a
  apply ((hp.coprime_iff_not_dvd.mpr a).symm.pow_right n).dvd_of_dvd_mul_left
  exact e ▸ Nat.dvd_factorial hd le

theorem relative_power [Finite D] (hp : p.Prime) (away : ¬p ∣ r)
    (t : ∀ d, 0 < d → d ≤ Nat.card D → ¬p ∣ d → d ∣ r)
    (f : G →* D) (rel : ¬p ∣ Nat.card (a.ker.map f)) {x : G}
    (base : a x ^ r = 1) : f x ^ r = 1 := by
  have m : f (x^r) ∈ a.ker.map f := ⟨x^r,(map_pow a x r).trans base,rfl⟩
  have e : f x ^ (r * Nat.card (a.ker.map f)) = 1 := by
    rw [pow_mul,← map_pow]
    exact congrArg Subtype.val (show (⟨_,m⟩ : a.ker.map f) ^ Nat.card (a.ker.map f) = 1 from pow_card_eq_one')
  apply orderOf_dvd_iff_pow_eq_one.mp
  exact t _ (orderOf_pos _) (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard _))
    (fun l => (hp.dvd_mul.mp (l.trans (orderOf_dvd_of_pow_eq_one e))).elim away rel)

theorem Extends.bounded {U : Type} [Group U] [TopologicalSpace U]
    (h : Extends p U S r a) (hp : p.Prime) (away : ¬p ∣ r)
    (t : ∀ d, 0 < d → d ≤ m → ¬p ∣ d → d ∣ r) (kill : ∀ x ∈ S, a x ^ r = 1)
    {j : B →* U} (c : Continuous j) (s : Surjective j) :
    GivesThrough p B m a := by
  intro D _ _ f o le rel
  obtain ⟨g,op,u⟩ := h D f o (fun x hx => relative_power hp away
    (fun d hd l => t d hd (l.trans le)) f rel (kill x hx)) rel
  exact ⟨g.comp j,op.preimage c,u.comp s⟩


open Filter
theorem GivesThrough.limit [Group.FG G] [Finite Q] (T : (G →* Q) → Prop)
    (h : ∀ m, ∃ a, T a ∧ GivesThrough p B m a) :
    ∃ a, T a ∧ ∀ m, GivesThrough p B m a := by
  have : Finite (G →* Q) := hom_finite _ _
  obtain ⟨a,ha⟩ := (frequently_exists (l := atTop)
    (p := fun a m => T a ∧ GivesThrough p B m a)).mp (Eventually.frequently (Eventually.of_forall h))
  refine ⟨a,ha.exists.choose_spec.1,fun m D _ _ f s le rel => ?_⟩
  obtain ⟨n,⟨_,b⟩,mn⟩ := (ha.and_eventually (eventually_ge_atTop m)).exists
  exact b D f s (le.trans mn) rel

theorem GivesThrough.extend [TopologicalSpace Q] [DiscreteTopology Q] [Finite Q]
    [IsTopologicalGroup B] (hp : p.Prime) (s : Surjective a)
    (h : ∀ m, GivesThrough p B m a) :
    ∃ v : completion G →ₜ* Q, Surjective v ∧ Gives p B v.toMonoidHom ∧
      ∀ g, v (incl G g) = a g := by
  obtain ⟨v,e⟩ := extend_compact a
  refine ⟨v,fun b => ?_,?_,e⟩
  · obtain ⟨g,rfl⟩ := s b
    exact ⟨_,e g⟩
  intro D _ _ _ _ f c sur k
  have onto : Surjective (f.comp (incl G)) := by
    have d : DenseRange (f.comp (incl G)) := sur.denseRange.comp (incl_dense G) c
    exact fun x => (isClosed_discrete (Set.range (f.comp (incl G)))).closure_subset (d x)
  obtain ⟨g,op,u⟩ := h _ D _ onto le_rfl (fun m =>
    relative_order hp v.toMonoidHom v.continuous f c k
      (m.trans (Subgroup.card_dvd_of_le (by
        rintro _ ⟨x,m,rfl⟩
        exact ⟨_,(e x).trans m,rfl⟩))))
  exact ⟨g,continuous_discrete op,u⟩

end CatLib.Frobenius.External.Companion.Specialization.Images
