/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 11:26:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.WeilBasis

/-! # Extension by a periodic Frobenius operator
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open External.Companion Filter Topology
variable {G H A : Type} [Group G] [Group H] [Group A] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [TotallyDisconnectedSpace G] {d : G →* ProInt} {a : G} {b : A}
local notation "Fr" => External.Companion.frobenius

theorem finite_hull {f : H →* A} (m : (range f).Finite) (o : IsOfFinOrder b)
    (φ : H ≃* H) (h : ∀ x, f (φ x) = b * f x * b⁻¹) :
    ∃ U : Subgroup A, Finite U ∧ b ∈ U ∧ ∀ x, f x ∈ U := by
  have z : Subgroup.zpowers b ≤ Subgroup.normalizer (f.range : Set A) := by
    rw [Subgroup.zpowers_le,Subgroup.mem_normalizer_iff]
    intro y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨φ x,h x⟩
    rintro ⟨x,t⟩
    obtain ⟨v,rfl⟩ := φ.surjective x
    rw [h] at t
    exact ⟨v,mul_left_cancel (mul_right_cancel t)⟩
  refine ⟨Subgroup.zpowers b ⊔ f.range,?_,(show Subgroup.zpowers b ≤ Subgroup.zpowers b ⊔ f.range from le_sup_left)
    (Subgroup.mem_zpowers b),
    fun x => (show f.range ≤ Subgroup.zpowers b ⊔ f.range from le_sup_right) ⟨x,rfl⟩⟩
  have q : ((Subgroup.zpowers b ⊔ f.range : Subgroup A) : Set A).Finite := by
    rw [Subgroup.coe_mul_of_left_le_normalizer_right _ _ z]
    exact Set.Finite.mul (finite_coe_iff.mp o.finite_zpowers) m
  exact q.to_subtype

theorem extend_periodic {f : d.ker →* A} (c : Continuous d) (e : d a = Fr)
    (l : ∀ x, ∀ᶠ y in 𝓝 x, f y = f x) (o : IsOfFinOrder b)
    (h : ∀ x, f (MulAut.conjNormal a x) = b * f x * b⁻¹) :
    ∃ B : G →* A, (∀ x, ∀ᶠ y in 𝓝 x, B y = B x) ∧ B a = b ∧ ∀ x : d.ker, B x.val = f x := by
  let _ : TopologicalSpace A := ⊥
  have : DiscreteTopology A := ⟨rfl⟩
  have : CompactSpace d.ker := isCompact_iff_compactSpace.mp (isClosed_eq c
    (continuous_const (y := (1 : ProInt)))).isCompact
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    tendsto_const_nhds.congr' ((l x).mono fun _ h => h.symm)
  obtain ⟨U,p,m,n⟩ := finite_hull (isCompact_range cf).finite_of_discrete o
    (MulAut.conjNormal a) h
  let f' := f.codRestrict U n
  let b' : U := ⟨b,m⟩
  have cf' : Continuous f' := continuous_induced_rng.mpr cf
  obtain ⟨F,t,_,y,w⟩ := FrobeniusExtension.extend c e (f := f'.prod (1 : d.ker →* ProInt))
    (cf'.prodMk continuous_const) (q := MonoidHom.snd U ProInt) continuous_snd
    (b := (b',Fr)) rfl (fun _ => rfl) (by
      intro x z hz
      have : z = MulAut.conjNormal a x := Subtype.ext hz
      subst z
      exact Prod.ext (Subtype.ext (h x)) (show (1 : ProInt) = Fr * 1 * Fr⁻¹ by simp))
  let B := U.subtype.comp ((MonoidHom.fst U ProInt).comp F)
  have cb : Continuous B := continuous_subtype_val.comp (continuous_fst.comp t)
  exact ⟨B,fun x => (cb.tendsto x).eventually ((isOpen_discrete {B x}).mem_nhds rfl),
    congrArg (fun z => U.subtype z.fst) y,fun x => congrArg (fun z => U.subtype z.fst) (w x)⟩

variable [TopologicalSpace H] {j : H →* G} {M : Type} [Monoid M]

theorem periodic_unit {u : M} (t : IsUnit u)
    (p : (range fun k : ℕ => u ^ k).Finite) : IsOfFinOrder t.unit := by
  by_contra b
  have i : Injective fun k : ℕ => u ^ k := by
    intro k l e
    apply (injective_pow_iff_not_isOfFinOrder.mpr b)
    apply Units.ext
    simpa using e
  have := (Set.finite_range_iff i).mp p
  exact _root_.not_finite ℕ

theorem extend_closed_periodic {L : H →* M} {u : M} (emb : IsClosedEmbedding j)
    (eq : d.ker = j.range) (c : Continuous d) (e : d a = Fr)
    (h : ∀ x, ∀ᶠ y in 𝓝 x, L y = L x) (t : IsUnit u)
    (p : (range fun k : ℕ => u ^ k).Finite)
    (i : ∀ x y, j y = a * j x * a⁻¹ → u * L x = L y * u) :
    ∃ B : G →* M, (∀ x, ∀ᶠ y in 𝓝 x, B y = B x) ∧ B a = u ∧ ∀ x, B (j x) = L x := by
  let r := j.codRestrict d.ker (fun x => eq.symm ▸ (show j x ∈ j.range from ⟨x,rfl⟩))
  have onto : Surjective r := by
    intro x
    obtain ⟨y,v⟩ := show x.val ∈ j.range by rw [← eq]; exact x.2
    exact ⟨y,Subtype.ext v⟩
  let f := (MulEquiv.ofBijective r ⟨fun _ _ q => emb.injective (congrArg Subtype.val q),onto⟩).symm
  have z (x : d.ker) : j (f x) = x.val := congrArg Subtype.val (f.symm_apply_apply x)
  have s : Continuous f := emb.isInducing.continuous_iff.mpr
    (by rw [show j ∘ f = Subtype.val from funext z]; exact continuous_subtype_val)
  let N := L.toHomUnits.comp f.toMonoidHom
  have m (x : d.ker) : ∀ᶠ y in 𝓝 x, N y = N x :=
    ((s.tendsto _).eventually (h (f x))).mono fun _ e => Units.ext e
  obtain ⟨B,b,y,w⟩ := extend_periodic c e m (periodic_unit t p) (fun x => by
    rw [eq_mul_inv_iff_mul_eq]
    exact Units.ext (i (f x) (f (MulAut.conjNormal a x)) (by rw [z,z]; rfl)).symm)
  exact ⟨(Units.coeHom M).comp B,fun x => (b x).mono fun _ e => congrArg Units.val e,
    congrArg Units.val y,fun x => (congrArg Units.val (w (r x))).trans
      (congrArg L (f.apply_symm_apply x))⟩

end CatLib.Frobenius.Deformation
