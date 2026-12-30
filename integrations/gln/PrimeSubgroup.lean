/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:51:40 +08:00
-/
import integrations.gln.BraidLabels
import CatLib.FusionCategory.Frobenius.PowerCover
import CatLib.FusionCategory.Frobenius.PrimeToInclusion

/-! # Finite-index comparison for the geometric groups

Use left exactness of profinite completion on a finite-index subgroup.
The quotient on the labels has order prime to the residue characteristic,
so every primary element is in the completed subgroup.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open External.Companion ArtinBraid BraidPadding ColoredBraid Sphere
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {G H F : Type} [Group G] [Group H] [Group F] [Finite F] {S : Set G} {T : Set H}
  {i : H →* G} {f : G →* F} {p n r : ℕ}

theorem completion_kernel (hp : p.Prime) (hd : ¬ p ∣ Nat.card F)
    (inj : Function.Injective i) (ker : i.range = f.ker) :
    ∃ j : primeCompletion H p →* primeCompletion G p, Continuous j ∧ Function.Injective j ∧
      ∀ x, j (primeToMap (completion H) p x) = primeToMap (completion G) p (Hat.map i x) := by
  have hi : Function.Injective (Hat.map i) := by
    apply P1.p1_all.lex H G i inj
    left
    rw [ker]
    exact Subgroup.finiteIndex_ker f
  apply primeTo_inclusion (i := (Hat.map i).toMonoidHom) hp (Hat.map i).continuous hi
  let : TopologicalSpace F := ⊥
  let : DiscreteTopology F := ⟨rfl⟩
  let b := Hat.lift f
  have op : IsOpen (b.toMonoidHom.ker : Set (Hat G)) :=
    (isOpen_discrete ({1} : Set F)).preimage b.continuous
  intro x hx
  have k := Primary.trivial hp b.toMonoidHom op hd hx
  have fact : x ∈ b.toMonoidHom.ker → x ∈ Set.range (Hat.map i) := by
    refine hat_ind (isClosed_imp op (isCompact_range (Hat.map i).continuous).isClosed)
      (fun g h => ?_) x
    have m : g ∈ i.range := by
      rw [ker]
      exact (Hat.lift_of f g).symm.trans h
    obtain ⟨y,rfl⟩ := m
    exact ⟨Hat.of y,Hat.lift_of _ y⟩
  exact fact k

theorem completed_inclusion (hp : p.Prime) (hd : ¬ p ∣ Nat.card F)
    (h : MarkedCover i f T S) (r : ℕ) :
    ∃ j : primePowerGroup T r p →* primePowerGroup S r p, Continuous j ∧
      Function.Injective j ∧ ∀ x, j (markPower T r p x) = markPower S r p (i x) := by
  obtain ⟨k,b,inj,ker,comm,_⟩ := h.quotient r
  obtain ⟨j,c,a,e⟩ := completion_kernel hp hd inj ker
  refine ⟨j,c,a,fun x => ?_⟩
  have m : Hat.map k (Hat.of (QuotientGroup.mk' _ x)) =
      Hat.of (QuotientGroup.mk' (TwistQuotient.relations S (fun _ => r)) (i x)) :=
    (Hat.lift_of (Hat.of.comp k) _).trans (congrArg Hat.of (comm x))
  exact (e _).trans (congrArg (primeToMap _ p) m)

abbrev pureGroup (n : ℕ) := (endpointPerm n).ker

theorem pure_cover (B : Subgroup (GroupOn n)) (h : pureGroup n ≤ B) :
    MarkedCover (Subgroup.inclusion h) (labels B) (twists (pureGroup n)) (twists B) := by
  refine ⟨Subgroup.inclusion_injective h,?_,?_,fun _ hx y => DiskTwist.conjugate hx y.val⟩
  · ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact g.property
    · intro hx
      exact ⟨⟨x.val,hx⟩,rfl⟩
  · ext x
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact hg
    · intro hx
      exact ⟨⟨x.val,DiskTwist.pure hx⟩,hx,rfl⟩

theorem label_order (hp : p.Prime) (large : n < p) :
    ¬ p ∣ Nat.card (Equiv.Perm (Fin n)) := by
  rw [Nat.card_perm,Nat.card_fin]
  exact fun h => large.not_ge ((Nat.Prime.dvd_factorial hp).mp h)

end CatLib.Frobenius.Gln.Braids
