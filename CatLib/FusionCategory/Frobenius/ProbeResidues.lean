/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:54:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.KummerProbes

/-! # The residue configuration at an interior probe -/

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

theorem contains_image {D : Subring K} (M : Detectors.Frame A K) (Y : RootFrame P)
    (sat : Full D) (c : ∀ a, algebraMap 𝕜 K a ∈ D) (coord : ∀ a, M.x Y a ∈ D)
    (a : P.S) : M.j a ∈ D := sat _ (integral_image (P := P) M.j (M.base_subring Y c coord) a)

omit [Algebra (AlgebraicClosure l) E] in
theorem interior_inertia {f : PartialMap K E} (Y : RootFrame P)
    (sat : Full f.dom) (h : Interior 𝕜 (M.x Y) (f.regular V))
    (u : P.S →+* E) (eq : ∀ a, u a = f.val (M.j a)) {b : P.G} {σ : stabilizing F V}
    (act : ∀ s, u (b • s) = σ.val (u s)) : b ∈ P.inertia (divisor w l) := by
  have mem := contains_image M Y (D := f.regular V) (PartialMap.full_regular sat) h.constants h.coords
  have m (s) : u s ∈ V := by
    rw [eq]
    exact (PartialMap.mem_regular.mp (mem s)).2
  let z : P.S →+* V := u.codRestrict V.toSubring m
  let r := (IsLocalRing.residue V).comp z
  have inj : Injective (r ∘ Y.root) := by
    intro i j same
    by_contra ne
    have v := PartialMap.unit_value ((f.regular V).sub_mem (h.coords i) (h.coords j))
      (h.inverse i j ne) (sub_ne_zero.mpr ((M.inj.comp Y.injective).ne ne))
    have a : r (Y.root i - Y.root j) = 0 := by rw [map_sub,sub_eq_zero]; exact same
    unfold r at a
    rw [RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
      V.valuation_lt_one_iff] at a
    change V.valuation (u _) < 1 at a
    rw [eq,map_sub] at a
    exact a.ne v
  refine ⟨_,inferInstance,r,nondegenerate Y r inj,fun s => ?_⟩
  unfold r
  rw [← sub_eq_zero,← map_sub,RingHom.comp_apply,IsLocalRing.residue_eq_zero_iff,
    V.valuation_lt_one_iff]
  change V.valuation (u _) < 1
  rw [map_sub,act]
  exact σ.property.2 _ (m _)

theorem point_rational (M : Detectors.Frame A K) (Y : RootFrame P) {f : PartialMap K E}
    (line : Line 𝕜 F V t) (sat : Full f.dom)
    (c : ∀ a, algebraMap 𝕜 K a ∈ f.dom) (sc : ∀ a, f.val (algebraMap 𝕜 K a) = algebraMap 𝕜 E a)
    (coord : ∀ i, M.x Y i ∈ f.dom)
    (rat : ∀ i, f.val (M.x Y i) ∈ (algebraMap F E).fieldRange) :
    ∃ u : P.S →+* E, (∀ s, u s = f.val (M.j s)) ∧
      ∀ a : Base w l, u (algebraMap _ _ a) ∈ range (algebraMap F E) := by
  let S := ((algebraMap F E).range.comap f.hom).map f.dom.subtype
  have eq (y) : y ∈ S ↔ y ∈ f.dom ∧ f.val y ∈ (algebraMap F E).fieldRange := by
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨a.2,(f.on_mem a.2).symm ▸ (show f.hom a ∈ (algebraMap F E).fieldRange from h)⟩
    rintro ⟨m,h⟩
    rw [f.on_mem m] at h
    exact ⟨⟨_,m⟩,h,rfl⟩
  have sub := M.base_subring Y (B := S)
    (fun a => (eq _).mpr ⟨c a,by rw [sc]; exact line.base _⟩)
    (fun i => (eq _).mpr ⟨coord i,rat i⟩)
  obtain ⟨u,e⟩ := f.applied (i := M.j) (contains_image M Y sat c coord)
  exact ⟨u,e,fun a => by rw [e]; exact ((eq _).mp (sub a)).2⟩

theorem point_power {f : PartialMap K E} (d : M.Presentation Y hn π m T y L)
    (line : Line 𝕜 F V t) (sat : Full f.dom)
    (c : ∀ a, algebraMap 𝕜 K a ∈ f.dom) (sc : ∀ a, f.val (algebraMap 𝕜 K a) = algebraMap 𝕜 E a)
    (coord : ∀ i, M.x Y i ∈ f.dom) (inj : Injective (f.val ∘ M.x Y))
    (rat : ∀ i, f.val (M.x Y i) ∈ (algebraMap F E).fieldRange)
    (int : (∀ i, x i ≠ 0) → Interior 𝕜 (M.x Y) (f.regular V))
    {s : P.S} (mT : s ∈ T) (σ : stabilizing F V) :
    (σ.val ^ level x m) (f.val (M.j s)) = f.val (M.j s) := by
  obtain ⟨u,e,h⟩ := point_rational M Y line sat c sc coord rat
  have dist : Injective (u ∘ Y.root) := by
    have same : u ∘ Y.root = f.val ∘ M.x Y := funext fun i => e _
    rwa [same]
  obtain ⟨a,ca,act⟩ := line.inertia (P := P) u h (nondegenerate Y u dist) σ
  have pure : a ∈ Y.perm.ker := by
    apply MonoidHom.mem_ker.mpr
    apply Equiv.ext
    intro i
    apply dist
    change u (Y.root (Y.perm a i)) = u (Y.root i)
    rw [Y.act,act,e]
    obtain ⟨r,hr⟩ := rat i
    change algebraMap F E r = f.val (M.j (Y.root i)) at hr
    rw [← hr,σ.val.commutes]
  let b : A.degree.ker := ⟨a,A.valuation_inertia a (curve_valuation ca)⟩
  have killed : π (b^level x m) = 1 := by
    unfold level
    split_ifs with tor
    · rw [pow_one]
      exact d.bounded.unram b (interior_inertia Y sat (int tor) u e (σ := σ) act)
    rw [map_pow]
    exact d.bounded.curves b ca pure
  have fixed : (a ^ level x m) • s = s := (d.detects.detects _).mp killed _ mT
  have iter (q : ℕ) : u ((a^q) • s) = (σ.val^q) (u s) := by
    induction q with
    | zero => simp
    | succ q ih => rw [pow_succ',pow_succ' σ.val,mul_smul,act,ih,AlgEquiv.mul_apply]
  rw [← e,← iter,fixed]

end Axis

end CatLib.Frobenius.External.Companion.Specialization
