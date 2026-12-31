/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:21:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalizedPoints

/-! # Open kernels of the reduced deck representations -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Detectors

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension Mixed
variable {S L K E : Type} [CommRing S] [Field L] [Field K] [Field E] {p : ℕ} {j : S →+* K}
open ColoredCoordinates ColoredBraid Arrangement Arrangement.Diagonal MvPolynomial
variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l : Type} [Field l] [Finite l]
    [Algebra (AlgebraicClosure l) K]

local notation "𝕜" => AlgebraicClosure l
open Filter Topology

variable {P : NormalExtension (Base w l)} {A : Constants P l}
    {M : Frame A K} {Y : RootFrame P}

namespace Frame

variable (M Y) [ExpChar K p] (d : PureExtension M.j p)

include d in
theorem deck_injective : Injective (M.deck Y) := by
  intro a b h
  apply Subtype.ext
  apply AlgEquiv.ext
  intro x
  obtain ⟨n,s,t,_,e⟩ := d.clear x
  have eq (u) : a.val (M.j u) = b.val (M.j u) := by rw [← M.acts,h,M.acts]
  apply iterateFrobenius_inj K p n
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← map_pow,← e,
    map_div₀,map_div₀,eq,eq]

def automorphism : A.degree.ker ≃* M.group Y :=
  (MulEquiv.ofBijective (M.deck Y) ⟨M.deck_injective Y d,M.deck_onto Y⟩).symm

theorem restrict (a : A.degree.ker) (s) :
    (M.automorphism Y d a).val (M.j s) = M.j (a.val • s) := by
  rw [← M.acts,show M.deck Y (M.automorphism Y d a) = a from (M.automorphism Y d).symm_apply_apply a]

theorem eventually_fixed (x : K) :
    ∀ᶠ a in 𝓝 (1 : A.degree.ker), (M.automorphism Y d a).val x = x := by
  have h (s : P.S) : ∀ᶠ a in 𝓝 (1 : A.degree.ker), a.val • s = s := by
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp
      ((P.locally s).comp_continuous continuous_subtype_val) (1 : A.degree.ker)] with a e
    exact e.trans (one_smul P.G s)
  obtain ⟨n,s,t,_,e⟩ := d.clear x
  filter_upwards [h s,h t] with a u v
  apply iterateFrobenius_inj K p n
  rw [iterateFrobenius_def,iterateFrobenius_def,← map_pow,← e,map_div₀,M.restrict,
    M.restrict,u,v]

open IsLocalRing
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z : Fin n → N}
    {φ : G →* RingAut N} {Δ : Subgroup G}
variable (b : SpecialFiber V W (AlgebraicClosure l) (M.x Y) (colorPerm w) Δ φ z) [Finite G]

variable {M Y}

def reduction : A.degree.ker →* G :=
  b.map.comp (M.automorphism Y d).toMonoidHom

theorem reduction_onto [IsAlgClosed K] :
    Surjective (reduction d b) := by
  let F := fixedField 𝕜 (M.x Y)
  have : Algebra.IsAlgebraic F K := (M.above _ (M.base_subring Y F.algebraMap_mem
    (fun u => IntermediateField.subset_adjoin 𝕜 _ (mem_range_self u)))).1
  exact b.onto.comp (M.automorphism Y d).surjective

theorem reduction_op : IsOpen ((reduction d b).ker : Set A.degree.ker) := by
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  have h (g : G) : ∀ᶠ a in 𝓝 (1 : A.degree.ker), reduction d b a = g → g = 1 := by
    by_cases eq : g = 1
    · exact Eventually.of_forall fun _ _ => eq
    obtain ⟨x,hx⟩ := not_forall.mp (mt (b.faithful (g := g)) eq)
    filter_upwards [M.eventually_fixed Y d (b.ψ x)] with a ha
    intro ea
    exact (hx (by rw [← ea]; exact (b.action _ _).trans ha)).elim
  filter_upwards [eventually_all.mpr h] with a ha
  exact ha _ rfl

end Frame

end Detectors

end CatLib.Frobenius.External.Companion.Specialization
