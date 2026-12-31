/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:55:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ProbeResidues

/-! # The ramification test for finite configuration layers -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] {P : NormalExtension (Base w l)} {A : Constants P l}

local notation "𝕜" => AlgebraicClosure l

open Detectors Detectors.Frame

variable {M : Detectors.Frame A K} {Y : RootFrame P}

open IntermediateField

variable {hn : (n:AlgebraicClosure l) ≠ 0} {Q : Type} [Group Q] {π : A.degree.ker →* Q}
    {T : Set P.S} {m : ℕ} {y : Form n → Kˣ}

variable {L : IntermediateField (AlgebraicClosure l) K}

open Filter

variable {F E : Type} [Field F] [Field E] [Algebra F E] [Algebra (AlgebraicClosure l) E]
    {V : ValuationSubring E} {t : E} {G : Filter (PartialMap K E)} {x : Fin n → AlgebraicClosure l}
    {i : Choice (Form n)} {w₀ : Flag (AlgebraicClosure l)
      (values (units (M.independent Y) hn)) i n}

omit [Algebra (AlgebraicClosure l) E] in
theorem generic_distinct (g : Generic G) (M : Detectors.Frame A K) (Y : RootFrame P) :
    ∀ᶠ f in G, Injective (f.val ∘ M.x Y) := by
  have h : ∀ᶠ f in G, ∀ i j, i ≠ j → f.val (M.x Y i) ≠ f.val (M.x Y j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases ne : i = j
    · exact Eventually.of_forall (fun _ e => (e ne).elim)
    have d : M.x Y i - M.x Y j ≠ 0 := sub_ne_zero.mpr ((M.inj.comp Y.injective).ne ne)
    filter_upwards [g (M.x Y i),g (M.x Y j),g.nz d] with f a b z
    intro _ same
    apply z
    rw [sub_eq_add_neg,f.add a (f.dom.neg_mem b),f.on_mem a,f.on_mem (f.dom.neg_mem b)]
    rw [f.on_mem a,f.on_mem b] at same
    change f.hom _ + f.hom (-(⟨_,b⟩ : f.dom)) = 0
    rw [map_neg,same,add_neg_cancel]
  exact h.mono fun _ q i j e => Classical.byContradiction fun ne => q i j ne e

theorem point_test (d : M.Presentation Y hn π m T y L)
    (line : Line 𝕜 F V t) (g : Generic G)
    (fit : ∀ᶠ f in G, Fits F V m x (values (w₀.coord y)) (w₀.rooted y) f)
    {s : P.S} (hs : s ∈ T) :
    ∀ᶠ f in G, ∀ σ : stabilizing F V,
      (σ.val ^ level x m) (f.val (M.j s)) = f.val (M.j s) := by
  have one : ∃ b, units (M.independent Y) hn b = 1 := ⟨none,Units.ext rfl⟩
  have coords : ∀ᶠ f in G, ∀ i, M.x Y i ∈ f.dom := eventually_all.mpr (fun _ => g _)
  have rat : ∀ᶠ f in G, ∀ i, f.val (M.x Y i) ∈ (algebraMap F E).fieldRange :=
    eventually_all.mpr fun i =>
      rational_base line one d.root g fit (⟨_,M.x_mem Y hn i⟩ : M.field Y hn)
  have sc (a) : algebraMap 𝕜 K a ∈ w₀.rooted y :=
    (show ring 𝕜 (weight (units (M.independent Y) hn)) i ≤ _ from le_sup_left)
      ((affine 𝕜 _ _).algebraMap_mem a)
  have reg : ∀ᶠ f in G, (∀ j, x j ≠ 0) → Interior 𝕜 (M.x Y) (f.regular V) := by
    by_cases e : ∀ j, x j ≠ 0
    · filter_upwards [fit,ratios_regular d.root g fit e] with f h all _
      exact torus_interior (M.independent Y) hn (fun a =>
        PartialMap.mem_regular.mpr ⟨h.le (sc a),h.regular _ (sc a)⟩) all
    exact Eventually.of_forall (fun _ w => (e w).elim)
  filter_upwards [fit,coords,rat,reg,generic_distinct g M Y] with f h a b c t
  exact point_power d line h.full (fun a => h.le (sc a)) h.scalar a t b c hs

variable {p : ℕ} [Fact p.Prime] [CharP l p] [CharP F p] [Algebra.IsAlgebraic F E]

include p in
theorem admissible (d : M.Presentation Y hn π m T y L) (line : Line 𝕜 F V t)
    (w₀ : Flag 𝕜 (values (units (M.independent Y) hn)) i n) :
    Admissible F V m (values (w₀.coord y)) (w₀.rooted y) L := by
  intro x G g fit a ha
  have one : ∃ b, units (M.independent Y) hn b = 1 := ⟨none,Units.ext rfl⟩
  have base (c : M.field Y hn) :
      ∀ᶠ f in G, f.val (algebraMap (M.field Y hn) K c) ∈ (algebraMap F E).fieldRange :=
    rational_base line one d.root g fit c
  have : CharP (M.field Y hn) p := (M.field Y hn).charP p
  let U := tame F V (level x m)
  rw [d.generated] at ha
  change a ∈ adjoin (M.field Y hn) (M.gens T y) at ha
  refine g.adjoin_mem (fun _ => U.toSubfield) (fun c => ?_) ?_ ha
  · filter_upwards [base c] with f h
    obtain ⟨q,e⟩ := h
    rw [← e]
    exact U.algebraMap_mem _
  rintro _ (⟨s,hs,rfl⟩|⟨b,rfl⟩)
  · filter_upwards [point_test d line g fit hs,g.separable p base (M.separable Y hn s)]
      with f fix sep
    exact mem_tame.mpr ⟨sep,fix⟩
  have sep : IsSeparable (M.field Y hn) (y b).val := by
    apply root_separable d.primeTo (y b).ne_zero
    rw [← Units.val_pow_eq_pow_val,d.root]
    exact subset_adjoin _ _ (mem_range_self (f := values (units (M.independent Y) hn)) b)
  filter_upwards [specialized_roots line d.pos one d.root g fit b,g.separable p base sep]
    with f fix s
  exact mem_tame.mpr ⟨s,fix⟩

end Axis

end CatLib.Frobenius.External.Companion.Specialization
