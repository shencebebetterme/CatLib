/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 00:47:01 +08:00
-/
import integrations.gln.LocalModels
import CatLib.FusionCategory.Frobenius.FiniteLabels

/-! # The ordering cover of the arithmetic group

Every pair giving our marked action induces the identity on endpoint
permutations. Over residue characteristic greater than the number of
strands this quotient survives both geometric quotients.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open ArtinBraid BraidPadding External.Companion ColoredBraid Sphere
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
open PadicSections.GrothendieckTeichmullerTheory.K
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {p n r e : ℕ} {I : Type*} {m : ProfiniteInt₃} {f : F2}
  {H : Subgroup (GroupOn n)} {φ : primeCompletion H p ≃ₜ* primeCompletion H p}

theorem Acts.unique {u v : Whole n →ₜ* Whole n} (a : Acts m f u) (b : Acts m f v) :
    ∀ x, u x = v x := by
  have h : u.toMonoidHom.comp Hat.of = v.toMonoidHom.comp Hat.of := by
    apply PresentedGroup.ext
    intro i
    change u (Hat.of (generator n i)) = v (Hat.of (generator n i))
    rw [← letter_rev i]
    exact (a _ (by omega)).trans (b _ (by omega)).symm
  exact hat_ext u.continuous v.continuous (fun g => DFunLike.congr_fun h g)

def labels (H : Subgroup (GroupOn n)) := (endpointPerm n).comp H.subtype

theorem FromPair.labels_fixed (a : IsGrothendieckTeichmullerPair m f)
    (h : FromPair m f p H φ) : PreservesLabels (labels H) p φ := by
  let : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  obtain ⟨v,⟨u,acts,i⟩,eq⟩ := h
  obtain ⟨w,ε,_,words,c,b,perm,_⟩ := permutation_action n a
  intro β closed e
  have ct : Continuous β := continuous_iff_isClosed.mpr (fun W _ => closed W)
  have ce : Continuous ε := continuous_iff_isClosed.mpr (fun W _ => c W)
  have same (z : Hat H) : β (primeToMap (completion H) p z) = ε (Hat.map H.subtype z) := by
    apply hat_ext (ct.comp primeToMap_continuous) (ce.comp (Hat.map H.subtype).continuous) _ z
    intro g
    change β (mark H p g) = ε (Hat.map H.subtype (Hat.of g))
    rw [e,show Hat.map H.subtype (Hat.of g) = Hat.of g.val from Hat.lift_of _ g,b]
    rfl
  intro x
  obtain ⟨z,rfl⟩ := primeToMap_surjective x
  rw [eq,same,same,i,acts.unique words,perm]

variable [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]}

theorem LocalPair.ordering (L : LocalPair ι) (w : Fin n → I) (large : n < p)
    (U : (L.model w r).QuotientAction e) :
    Nonempty (MarkedFrobenius.Labels U (labels (stabilizer w))) := by
  have hp := Fact.out (p := p.Prime)
  refine (L.model w r).labels U hp ?_ (fun g h => DiskTwist.pure h)
    ((L.realizes w r).labels_fixed L.pair)
  rw [Nat.card_perm,Nat.card_fin]
  exact fun h => large.not_ge ((Nat.Prime.dvd_factorial hp).mp h)

end CatLib.Frobenius.Gln.Braids
