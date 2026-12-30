/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:32:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimeToQuotient
public import CatLib.FusionCategory.Frobenius.PowerRigidity

/-! # The power quotient after prime-to-p completion

Starting with the maximal prime-to-p completion of the open group,
imposing the meridian powers cuts out precisely the maximal prime-to-p
completion of the discrete power quotient. Both groups are canonical.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set TwistQuotient
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {G B : Type} [Group G] [Group B] [TopologicalSpace B]
  [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
  {p r : ℕ} {S : Set G}

abbrev primeCompletion (G : Type) [Group G] (p : ℕ) := primeToGroup (completion G) p

def mark (G : Type) [Group G] (p : ℕ) : G →* primeCompletion G p :=
  (primeToMap (completion G) p).comp (incl G)

theorem mark_dense (G : Type) [Group G] (p : ℕ) : DenseRange (mark G p) :=
  primeToMap_surjective.denseRange.comp (incl_dense _) primeToMap_continuous

theorem Away.extend (h : Away p B) (f : G →* B) :
    ∃ t : primeCompletion G p →* B, Continuous t ∧ ∀ g, t (mark G p g) = f g := by
  obtain ⟨F,hF⟩ := extend_compact f
  obtain ⟨t,c,e⟩ := h.factor (s := F.toMonoidHom) F.continuous
  exact ⟨t,c,fun g => (e _).trans (hF g)⟩

abbrev primePowerGroup (S : Set G) (r p : ℕ) := primeCompletion (powerGroup S r) p

def markPower (S : Set G) (r p : ℕ) : G →* primePowerGroup S r p :=
  (primeToMap _ p).comp (project S r)

theorem markPower_dense (S : Set G) (r p : ℕ) : DenseRange (markPower S r p) :=
  primeToMap_surjective.denseRange.comp (project_dense _ _) primeToMap_continuous

theorem markPower_kill (r p : ℕ) {g : G} (hg : g ∈ S) :
    markPower S r p (g^r) = 1 := by
  rw [markPower,MonoidHom.comp_apply,project_power _ _ hg,map_one]

theorem Away.extend_powers (h : Away p B) (f : G →* B) (kill : ∀ g ∈ S, f (g^r) = 1) :
    ∃ t : primePowerGroup S r p →* B, Continuous t ∧ ∀ g, t (markPower S r p g) = f g := by
  have ker : relations S (fun _ => r) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g,hg,rfl⟩
    exact kill g hg
  obtain ⟨t,c,e⟩ := h.extend (QuotientGroup.lift _ f ker)
  exact ⟨t,c,fun g => e (QuotientGroup.mk' _ g)⟩

/-- A sphere test group with the specified ordered punctures. -/
def primeSphere {I : Type} (hp : p.Prime) (L : List I) (nd : L.Nodup) (ex : ∀ i, i ∈ L) :
    SpherePresentation I (primeCompletion (FreeGroup I) p) p where
  quotient := primeToMap _ p
  comparison := primeToMap_comparison hp
  covers := primeToMap_covers hp
  word := L
  distinct := nd
  all := ex

theorem primePowerQuotient (hp : p.Prime) (S : Set G) (r : ℕ) :
    ∃ s : primeCompletion G p →* primePowerGroup S r p, Continuous s ∧
      Function.Surjective s ∧ (∀ g, s (mark G p g) = markPower S r p g) ∧
      PowerKernel s (mark G p '' S) r := by
  obtain ⟨s,c,e⟩ := (primeToGroup_away (P := geometric S r) hp).extend (markPower S r p)
  refine ⟨s,c,?_,e,?_,?_⟩
  · intro x
    exact (markPower_dense S r p).induction_on (p := fun a => a ∈ range s) x
      (isCompact_range c).isClosed (fun g => ⟨mark G p g,e g⟩)
  · rintro _ ⟨g,hg,rfl⟩
    rw [← map_pow,e,markPower_kill r p hg]
  let L := Subgroup.normalClosure ((fun x => x^r) '' (mark G p '' S))
  let N := L.topologicalClosure
  have nn : N.Normal := L.is_normal_topologicalClosure
  have cl : IsClosed (N : Set (primeCompletion G p)) := L.isClosed_topologicalClosure
  have := quotient_disconnected N cl
  let f := QuotientGroup.mk' N
  have q : Away p (primeCompletion G p ⧸ N) :=
    (primeToGroup_away (P := completion G) hp).quotient hp N cl
  have kill : ∀ g ∈ S, f (mark G p (g^r)) = 1 := by
    intro g hg
    rw [map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr
      (L.le_topologicalClosure (Subgroup.subset_normalClosure ⟨_,⟨g,hg,rfl⟩,rfl⟩))
  obtain ⟨t,d,z⟩ := q.extend_powers (f.comp (mark G p)) kill
  have cf : Continuous f := QuotientGroup.continuous_mk
  have eq : t ∘ s = f := (mark_dense G p).equalizer (d.comp c) cf (funext fun g => by
    rw [Function.comp_apply,Function.comp_apply,e]; exact z g)
  intro x hx
  have m : f x = 1 := by rw [← eq,Function.comp_apply,show s x = 1 from hx,map_one]
  exact (QuotientGroup.eq_one_iff (N := N) x).mp m

end CatLib.Frobenius.External.Companion
