/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 13:53:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntegralGerms

/-! # Finite limits of algebraic functions on shrinking loops -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Mixed.Loops

open Filter Topology Shrinking
open scoped unitInterval
variable {α β : Type} {v : Filter α} {u : Ultrafilter β}

abbrev Curves (u : Ultrafilter β) := Germ (u : Filter β) C(I,ℂ)
abbrev Samples (v : Filter α) (u : Ultrafilter β) := Germ v (Curves u)

def curve (u : Ultrafilter β) : (β → C(I,ℂ)) →+* Curves u := Germ.coeRingHom _

def readAt (i : β) (t : I) : (β → C(I,ℂ)) →+* ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ t).toRingHom.comp (Pi.evalRingHom _ i)

def converging (u : Ultrafilter β) : Subring (β → C(I,ℂ)) := settles u readAt ⊤

theorem convergence (x : β → C(I,ℂ)) :
    x ∈ converging u ↔ ∃ c, Converges u (fun i t => x i t) c :=
  ⟨fun ⟨c,_,h⟩ => ⟨c,h⟩,fun ⟨c,h⟩ => ⟨c,Subring.mem_top _,h⟩⟩

theorem converging_closed : Closed (converging u) := by
  rintro x ⟨P,m,e⟩
  let j := (converging u).subtype
  obtain ⟨ψ,t,_⟩ := point (ℓ := fun i a => (readAt i a).comp j) (u := u) (T := ⊤)
    (fun x => x.2)
  obtain ⟨c,h⟩ := same_limit (u := u) (fun i a => x i a) (fun i => (x i).continuous)
    (Polynomial.finite_setOfPred_isRoot (m.map ψ).ne_zero) (by
      intro s
      apply bounded_root m (f := fun i => (readAt i (s i)).comp j) (g := ψ)
        (fun a => t a s)
      intro i
      change P.eval₂ _ (readAt i (s i) x) = 0
      rw [← Polynomial.hom_eval₂]
      exact (congrArg (readAt i (s i)) e).trans (map_zero _))
  exact (convergence _).mpr ⟨c,h⟩

def Limits (u : Ultrafilter β) : Subring (Curves u) := (converging u).map (curve u)

def HasLimit (x : Curves u) (c : ℂ) : Prop :=
  ∃ y : β → C(I,ℂ), curve u y = x ∧ Converges u (fun i t => y i t) c

theorem limit_iff {x : β → C(I,ℂ)} {c : ℂ} :
    HasLimit (curve u x) c ↔ Converges u (fun i t => x i t) c := by
  refine ⟨?_,fun h => ⟨_,rfl,h⟩⟩
  rintro ⟨y,e,h⟩ t
  exact (h t).congr' ((Germ.coe_eq.mp e).mono fun i hi =>
    DFunLike.congr_fun hi (t i))

theorem limits_iff {x : Curves u} : x ∈ Limits u ↔ ∃ c, HasLimit x c := by
  constructor
  · rintro ⟨y,m,rfl⟩
    obtain ⟨c,h⟩ := (convergence _).mp m
    exact ⟨c,y,rfl,h⟩
  rintro ⟨c,y,e,h⟩
  exact ⟨y,(convergence _).mpr ⟨c,h⟩,e⟩

theorem limits_closed : Closed (Limits u) := by
  apply germ_closed
  have e : (Limits u).comap (Germ.coeRingHom (u : Filter β)) = converging u := by
    ext x
    rw [Subring.mem_comap,limits_iff,convergence]
    exact exists_congr (fun _ => limit_iff)
  rw [e]
  exact converging_closed

theorem samples_closed [v.NeBot] : Closed (often v (Limits u)) :=
  limits_closed.often_closed

theorem uniform {c : ℂ} {x : β → C(I,ℂ)} (h : Converges u (fun i t => x i t) c)
    {s : Set ℂ} (m : s ∈ 𝓝 c) : ∀ᶠ i in (u : Filter β), ∀ t, x i t ∈ s := by
  let t (i : β) := if e : ∃ t, x i t ∉ s then e.choose else 0
  filter_upwards [(h t) m] with i a
  by_contra! e
  change x i (t i) ∈ s at a
  rw [show t i = e.choose from dite_eq_left e] at a
  exact e.choose_spec a

end Mixed.Loops

end CatLib.Frobenius.External.Companion.Specialization
