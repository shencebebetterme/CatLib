/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 23:51:12 +08:00
-/
import integrations.gln.BraidAction

/-! # Label preservation and conjugators for arbitrary disks

On every conjugate of a prefix twist, the new conjugator can be chosen
pure. This strengthening is needed to obtain conjugacy in the colored
group itself, including for words with repeated colors.
-/

noncomputable section
namespace CatLib.Frobenius.Gln.Braids
open ArtinBraid BraidPadding External.Companion
open PadicSections.GrothendieckTeichmullerTheory
open PadicSections.GrothendieckTeichmullerTheory.ProfiniteBraidAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open PadicSections.GrothendieckTeichmullerTheory.K

variable {n : ℕ} {m : ProfiniteInt₃} {f : F2}

private theorem fixed_transposition {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
    (g : P) (h : g ^ 2 = 1) : lp g m = g := by
  rw [PadicSections.GrothendieckTeichmullerTheory.lp, ← mul_profinitePow_of_commute (Commute.refl _),
    ← pow_two,h,one_profinitePow,one_mul]

/-- The generator formula specifies the full action, before passage
to a colored cover or a power quotient. -/
def Acts (m : ProfiniteInt₃) (f : F2) (u : Whole n →ₜ* Whole n) : Prop :=
  ∀ i < n-1, u (strands n i) = sa (ph _ f) (mu _ m) (strands n) i

theorem permutation_action (n : ℕ) (a : IsGrothendieckTeichmullerPair m f) :
    ∃ (u : Whole n →ₜ* Whole n) (ε : Whole n →* Equiv.Perm (Fin n)),
      Function.Bijective u ∧ Acts m f u ∧ (∀ W : Set _, IsClosed (ε ⁻¹' W)) ∧
      (∀ x, ε (Hat.of x) = endpointPerm n x) ∧ (∀ x, ε (u x) = ε x) ∧
      ∀ x : GroupOn n, DiskTwist x →
        ∃ b, ε b = 1 ∧ u (Hat.of x) = b * lp (Hat.of x) m * b⁻¹ := by
  let : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
  let : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩
  let ε := Hat.lift (endpointPerm n)
  have ε₀ (x) : ε (Hat.of x) = endpointPerm n x := Hat.lift_of _ x
  obtain ⟨u,bij,s,o⟩ := teich_action n a
  have h (i : ℕ) (hi : i < n-1) : ε (u (strands n i)) = ε (strands n i) := by
    let g := strands n i
    have h₁ : yy (strands n) i ∈ ε.toMonoidHom.ker := by
      change ε (yy (strands n) i) = 1
      rw [← map_yy Hat.of (s := letter n) (t := strands n) (fun _ (_ : _ < i) => rfl)
        i le_rfl,ε₀,yy_pure]
    have h₂ : ε (g ^ 2) = 1 := by
      change ε (Hat.of (letter n i) ^ 2) = 1
      rw [← map_pow,ε₀,letter_square]
    have h₃ : ε (ev (yy (strands n) i) (g ^ 2) f) = 1 :=
      ev_mem ε.toMonoidHom.ker (isClosed_eq ε.continuous continuous_const) h₁ h₂ f
    rw [s i hi]
    change ε ((ev (yy (strands n) i) (g ^ 2) f)⁻¹ * lp g m *
      ev (yy (strands n) i) (g ^ 2) f) = ε g
    rw [map_mul,map_mul,map_inv,h₃,inv_one,mul_one,one_mul,lp_map,
      fixed_transposition _ ((map_pow ε g 2).symm.trans h₂)]
  have e : (ε.toMonoidHom.comp u.toMonoidHom).comp Hat.of = ε.toMonoidHom.comp (Hat.of (G := GroupOn n)) := by
    apply PresentedGroup.ext
    intro i
    change ε (u (Hat.of (generator n i))) = ε (Hat.of (generator n i))
    rw [← letter_rev i]
    exact h _ (by omega)
  have perm (x) : ε (u x) = ε x :=
    hat_ext (ε.continuous.comp u.continuous) ε.continuous
      (fun g => DFunLike.congr_fun e g) x
  refine ⟨u,ε.toMonoidHom,bij,s,fun W => (isClosed_discrete W).preimage ε.continuous,ε₀,
    perm,fun x hx => ?_⟩
  obtain ⟨k,b,hk,rfl⟩ := disk_word hx
  refine ⟨u (Hat.of b) * (Hat.of b)⁻¹,?_,?_⟩
  · change ε (u (Hat.of b) * (Hat.of b)⁻¹) = 1
    rw [map_mul,map_inv,perm,mul_inv_cancel]
  rw [map_mul Hat.of,map_mul Hat.of,map_inv Hat.of,map_om Hat.of (s := letter n) (t := strands n)
    (fun j (_ : j < n) => rfl) k (by omega),lp_conj,map_mul,map_mul,map_inv,o k hk]
  group

end CatLib.Frobenius.Gln.Braids
