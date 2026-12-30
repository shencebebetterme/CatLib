/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:26:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CocycleDescent
public import CatLib.FusionCategory.Frobenius.CoverComparison

/-! # Descent across wild inertia

The geometric quotient of a punctured curve can kill wild inertia at
the punctures in addition to all inertia elsewhere. These extra
generators do not affect continuous cocycles with coefficients at a
different prime. No order bound on a finite quotient is needed here.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Set Filter Topology adicCocycles
set_option backward.isDefEq.respectTransparency false

variable {P B V : Type} [Group P] [TopologicalSpace P] [Group B]
  {p ℓ : ℕ} {s : P →* B} {D : Set P}

/-- After killing D one may also kill elements of pro-p order. -/
structure TameKernel (p : ℕ) (s : P →* B) (D : Set P) : Prop where
  kill : ∀ g ∈ D, s g = 1
  generate : (s.ker : Set P) ⊆ closure
    (Subgroup.normalClosure (D ∪ {x | x ∈ s.ker ∧ Primary p x}) : Set P)

theorem TameKernel.of_generators (h : ∀ g ∈ D, s g = 1)
    (e : (s.ker : Set P) ⊆ closure (Subgroup.normalClosure D : Set P)) :
    TameKernel p s D :=
  ⟨h,e.trans (closure_mono (Subgroup.normalClosure_mono subset_union_left))⟩

theorem TameKernel.vanish [AddCommGroup V] [Module ℂ V]
    [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ} {α : Representation ℂ B V}
    (h : TameKernel p s D) (hp : ℓ.Coprime p)
    (z : adicCocycles κ.toRingHom (pull α s)) (u : ∀ g ∈ D, eval g z = 0) :
    ∀ g ∈ s.ker, eval g z = 0 := by
  refine vanish_of_generators s ?_ h.generate z ?_
  · rintro g (m | ⟨m,_⟩)
    · exact h.kill g m
    exact m
  rintro g (m | ⟨m,w⟩)
  · exact u g m
  have triv : pull α s g = 1 := (congrArg α (show s g = 1 from m)).trans (map_one α)
  exact primary_cocycle_zero hp z.val z.property g w triv

theorem Primary.map {Q : Type} [Group Q] [TopologicalSpace Q] {x : P}
    (h : Primary p x) (f : P →* Q) (c : Continuous f) : Primary p (f x) := by
  simpa only [Primary,Function.comp_def,map_one,map_pow] using (c.tendsto 1).comp h

theorem Primary.trivial {D : Type} [Group D] (hp : p.Prime)
    (f : P →* D) (o : IsOpen (f.ker : Set P)) (hd : ¬ p ∣ Nat.card D)
    {x : P} (h : Primary p x) : f x = 1 := by
  obtain ⟨n,e⟩ := (h.eventually_mem (o.mem_nhds (f.ker.one_mem))).exists
  have d : f x ^ (p^n) = 1 := by rw [← map_pow]; exact e
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    ((hp.coprime_iff_not_dvd.mpr hd).pow_left n)
    (orderOf_dvd_of_pow_eq_one d) (orderOf_dvd_natCard _))

theorem Primary.subgroup {U : Subgroup P} {x : U} (h : Primary p x.val) :
    Primary p x :=
  IsInducing.subtypeVal.tendsto_nhds_iff.mpr h

variable [IsTopologicalGroup P]

theorem Primary.conjugate {x : P} (h : Primary p x) (b : P) :
    Primary p (b * x * b⁻¹) :=
  h.map (MulAut.conj b).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const)

/-- Killing only pro-p generators preserves every finite quotient of order
prime to p, even after passage to an arbitrary finite cover. -/
theorem TameKernel.covers (h : TameKernel p s ∅) (hp : p.Prime) : OnCovers p s := by
  intro U o le D _ hd f op
  let L := f.ker.map U.subtype
  have cl : IsClosed (L : Set P) := L.isClosed_of_isOpen (o.isOpenMap_subtype_val _ op)
  have sub : ∅ ∪ {x | x ∈ s.ker ∧ Primary p x} ⊆ (L.normalCore : Set P) := by
    rintro x (m | ⟨m,hx⟩)
    · exact m.elim
    intro b
    have mem : b*x*b⁻¹ ∈ s.ker := (inferInstance : s.ker.Normal).conj_mem x m b
    refine ⟨⟨_,le mem⟩,?_,rfl⟩
    exact Primary.trivial hp f op hd (Primary.subgroup (x := ⟨_,le mem⟩) (hx.conjugate b))
  have k : s.ker ≤ L :=
    h.generate.trans (closure_minimal
      ((Subgroup.normalClosure_le_normal sub).trans L.normalCore_le) cl)
  intro x hx
  obtain ⟨y,hy,e⟩ := k (show x.val ∈ s.ker from hx)
  exact Subtype.ext e ▸ hy

variable [CompactSpace P] [TotallyDisconnectedSpace P] [T2Space P]
  [TopologicalSpace B] [T2Space B]

theorem OnCovers.tame (h : OnCovers p s) (hp : p.Prime) (c : Continuous s) :
    TameKernel p s ∅ := by
  let U := Subgroup.normalClosure (∅ ∪ {x | x ∈ s.ker ∧ Primary p x})
  have := U.is_normal_topologicalClosure
  refine ⟨fun _ m => m.elim,h.ker_le c hp U.topologicalClosure U.isClosed_topologicalClosure ?_⟩
  exact fun x e d => U.le_topologicalClosure (Subgroup.subset_normalClosure (.inr ⟨e,d⟩))

theorem onCovers_iff (hp : p.Prime) (c : Continuous s) :
    OnCovers p s ↔ TameKernel p s ∅ :=
  ⟨fun h => h.tame hp c,fun h => h.covers hp⟩

end CatLib.Frobenius.External.Companion
