/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:56:55 +08:00
-/
module

public import CatLib.RepresentationTheory.Unitary
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.Matrix

/-! # Finite image representations in unitary coordinates

Average an inner product over the image group. On every invariant
subspace this gives a unitary basis. In any basis of dimension at least two,
the image closure misses some special unitary matrix.

The statements and diagonal argument follow quantum-topology 4934c65,
R1096, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.RepresentationTheory
open Module Matrix

/-- Restricting a finite action to an invariant subspace preserves finiteness. -/
theorem finite_subrepresentation {k G V : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] {ρ : Representation k G V} (h : (Set.range ρ).Finite)
    (W : Subrepresentation ρ) : (Set.range W.toRepresentation).Finite := by
  refine Set.Finite.of_finite_image (f := fun f => W.toSubmodule.subtype.comp f) ?_
    fun f _ g _ hfg => LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun hfg v)
  refine (h.image fun f => f.comp W.toSubmodule.subtype).subset ?_
  rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
  exact ⟨ρ g, ⟨g, rfl⟩, rfl⟩

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- The sum is taken over the image, so no topology or finiteness is
required on the original group. -/
theorem invariant_inner_of_finite_range (h : (Set.range ρ).Finite)
    (B : InnerProductSpace.Core ℂ V) :
    ∃ b : InnerProductSpace.Core ℂ V, ∀ g v w, b.inner (ρ g v) (ρ g w) = b.inner v w := by
  let H := ρ.asGroupHom.range
  let f : Representation ℂ H V := (Units.coeHom _).comp H.subtype
  let i : H → Set.range ρ := fun g => ⟨f g, by
    obtain ⟨a,ha⟩ := g.property
    exact ⟨a,(ρ.asGroupHom_apply a).symm.trans (congrArg Units.val ha)⟩⟩
  let := h.fintype
  let := Fintype.ofInjective i fun _ _ e => Subtype.ext (Units.ext (congrArg Subtype.val e))
  refine ⟨sumTranslatedInner f B,fun g => ?_⟩
  exact sumTranslatedInner_invariant f B (ρ.asGroupHom.rangeRestrict g)

/-- Every finite-image complex representation admits a unitary basis. -/
theorem exists_unitary_basis [FiniteDimensional ℂ V] (h : (Set.range ρ).Finite) :
    ∃ b : Basis (Fin (finrank ℂ V)) ℂ V, ∀ g,
      LinearMap.toMatrix b b (ρ g) ∈ unitaryGroup (Fin (finrank ℂ V)) ℂ := by
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (finrank ℂ V)) :=
    (Module.finBasis ℂ V).equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm
  let c : InnerProductSpace.Core ℂ V := {
    inner x y := inner ℂ (e x) (e y)
    conj_inner_symm := by intros; exact inner_conj_symm _ _
    re_inner_nonneg := fun _ => inner_self_nonneg
    add_left := by intros; simp only [map_add,inner_add_left]
    smul_left := by intros; simp only [map_smul,inner_smul_left]
    definite := fun x hx => e.map_eq_zero_iff.mp (inner_self_eq_zero.mp hx) }
  obtain ⟨d,hd⟩ := invariant_inner_of_finite_range h c
  let : NormedAddCommGroup V := d.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore d.toCore
  let b := stdOrthonormalBasis ℂ V
  refine ⟨b.toBasis,fun g => ?_⟩
  let u : V ≃ₗᵢ[ℂ] V := {
    toLinearEquiv := LinearEquiv.ofLinearMap (ρ g) (ρ g⁻¹)
      (by change ρ g * ρ g⁻¹ = 1; rw [← map_mul,mul_inv_cancel,map_one])
      (by change ρ g⁻¹ * ρ g = 1; rw [← map_mul,inv_mul_cancel,map_one])
    norm_map' := (LinearMap.norm_map_iff_inner_map_map (𝕜 := ℂ) (ρ g)).mpr (hd g) }
  exact u.toMatrix_mem_unitaryGroup b b

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A one-parameter diagonal subgroup already witnesses infinitude. -/
theorem infinite_specialUnitary [Nontrivial ι] :
    (specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)).Infinite := by
  obtain ⟨i,j,ne⟩ := exists_pair_ne ι
  let D (z : ℂ) := Matrix.diagonal fun k => if k = i then z else if k = j then star z else 1
  refine Set.infinite_of_injOn_mapsTo (f := fun t : ℝ => D (Complex.exp (t * Complex.I)))
    ?_ ?_ (Set.Icc_infinite (zero_lt_one : (0 : ℝ) < 1))
  · intro s hs t ht e
    have h := congrArg (fun A => (A i i).re) e
    simp only [D,Matrix.diagonal_apply_eq,ite_true,Complex.exp_ofReal_mul_I_re] at h
    have hi : (1 : ℝ) ≤ Real.pi := one_le_two.trans Real.two_le_pi
    exact Real.injOn_cos ⟨hs.1,hs.2.trans hi⟩ ⟨ht.1,ht.2.trans hi⟩ h
  intro t _
  let z := Complex.exp (t * Complex.I)
  have hz : (starRingEnd ℂ) z * z = 1 := by
    unfold z
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  have hz' : z * (starRingEnd ℂ) z = 1 := (mul_comm ..).trans hz
  change D z ∈ specialUnitaryGroup ι ℂ
  rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff']
  constructor
  · unfold D
    rw [star_eq_conjTranspose,diagonal_conjTranspose,diagonal_mul_diagonal,← diagonal_one]
    congr 1
    funext k
    change star (if k = i then z else if k = j then star z else 1) * _ = _
    by_cases ki : k = i
    · simp [ki,hz]
    by_cases kj : k = j
    · simp [kj,ne.symm,hz']
    simp [ki,kj]
  · unfold D
    rw [det_diagonal,Fintype.prod_eq_mul i j ne]
    · simpa [ne.symm] using hz'
    intro k hk
    simp [hk.1,hk.2]

/-- Even after taking closure, a finite-image representation cannot
contain the special unitary group in dimension at least two. -/
theorem finite_closure_not_universal [Nontrivial ι] (h : (Set.range ρ).Finite)
    (b : Basis ι ℂ V) :
    (closure (Set.range fun g => LinearMap.toMatrix b b (ρ g))).Finite ∧
      ¬ (specialUnitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) ⊆
        closure (Set.range fun g => LinearMap.toMatrix b b (ρ g)) := by
  have fin : (Set.range fun g => LinearMap.toMatrix b b (ρ g)).Finite := by
    rw [Set.range_comp' (LinearMap.toMatrix b b) ρ]
    exact h.image _
  rw [fin.isClosed.closure_eq]
  exact ⟨fin,fun le => infinite_specialUnitary (fin.subset le)⟩

end CatLib.RepresentationTheory
