/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 19:19:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicFrobeniusOperator

/-! # Extending cyclic geometric representations from a single Frobenius -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

variable {V G B : Type} [AddCommGroup V] [Module ℂ V] [Group G] [Group B]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {ρ : Representation ℂ B V} {u : (End ℂ V)ˣ}

variable [TopologicalSpace G] [IsTopologicalGroup G] {d : G →* ProInt} {a : G}
  [FiniteDimensional ℂ V] {v : V}

theorem conjugates {σ : Representation ℂ d.ker V} {T : Representation ℂ ProInt V}
    (s : ProInt →ₜ* G) (h : PlaceContinuous κ.toRingHom σ) (c : PlaceContinuous κ.toRingHom T)
    (i : ∀ x, T frobenius * σ x = σ (MulAut.conjNormal (s frobenius) x) * T frobenius)
    (z : ProInt) (x : d.ker) :
    T z * σ x = σ (MulAut.conjNormal (s z) x) * T z := by
  let r := (MulAut.conjNormal (H := d.ker)).comp s.toMonoidHom
  suffices ∀ y, T z * σ y = σ (r z y) * T z from this x
  apply proInt_induction (C := fun w => ∀ y, T w * σ y = σ (r w y) * T w)
  · rw [Set.ofPred_forall]
    refine isClosed_iInter fun y => ?_
    have t : Continuous (fun w => r w y) :=
      continuous_induced_rng.mpr ((s.continuous.mul continuous_const).mul s.continuous.inv)
    exact (c.mul (.const _)).closed_equal ((h.comp t).mul c)
  · intro y
    rw [map_one,map_one,one_mul,mul_one]
    rfl
  · intro z w p q y
    rw [map_mul,map_mul,MulAut.mul_apply,mul_assoc,q,← mul_assoc,p,mul_assoc]
  · intro w hw y
    have e := hw (r w⁻¹ y)
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one] at e
    change T w * σ (r w⁻¹ y) = σ y * T w at e
    calc
      _ = T w⁻¹ * (σ y * T w) * T w⁻¹ := by
        rw [mul_assoc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← e,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  exact i

variable [CompactSpace G] [TotallyDisconnectedSpace G]

/-- No determinant or semisimplicity assumption is needed. The cyclic
vector fixed by the lift supplies the two-sided bound on its powers. -/
theorem extend_cyclic {σ : Representation ℂ d.ker V}
    (c : Continuous d) (e : d a = frobenius) (h : PlaceContinuous κ.toRingHom σ)
    (k : Spanning σ v) (b : u.val v = v)
    (i : ∀ x, u.val * σ x = σ (MulAut.conjNormal a x) * u.val) :
    ∃ τ : Representation ℂ G V, PlaceContinuous κ.toRingHom τ ∧
      τ a = u.val ∧ ∀ x : d.ker, τ x.val = σ x := by
  have : CompactSpace d.ker := isCompact_iff_compactSpace.mp (isClosed_eq c
    (continuous_const (y := (1 : ProInt)))).isCompact
  obtain ⟨T,t,m⟩ := cyclic_operator (φ := MulAut.conjNormal a) h k b i
  obtain ⟨s,sa,ds⟩ := FrobeniusExtension.section_of_lift c e
  have j := conjugates s h t (by rw [m,sa]; exact i)
  let l : G → d.ker := fun g => ⟨g * (s (d g))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,ds,mul_inv_cancel]⟩
  have cl : Continuous l := continuous_induced_rng.mpr
    (continuous_id.mul (s.continuous.comp c).inv)
  have mul (x y : G) : l (x*y) = l x * MulAut.conjNormal (s (d x)) (l y) := by
    apply Subtype.ext
    change x*y * (s (d (x*y)))⁻¹ = x * (s (d x))⁻¹ *
      (s (d x) * (y * (s (d y))⁻¹) * (s (d x))⁻¹)
    rw [map_mul,map_mul]
    group
  let τ : Representation ℂ G V := {
    toFun g := σ (l g) * T (d g)
    map_one' := by
      have u : l 1 = 1 := Subtype.ext (show (1 : G) * (s (d 1))⁻¹ = 1 by
        rw [map_one,map_one,inv_one,one_mul])
      rw [u,map_one,map_one,map_one,one_mul]
    map_mul' x y := by
      rw [mul,map_mul,map_mul,map_mul,mul_assoc,← mul_assoc (σ (MulAut.conjNormal _ _)),
        ← j,mul_assoc,mul_assoc] }
  refine ⟨τ,(h.comp cl).mul (t.comp c),?_,fun x => ?_⟩
  · have la : l a = 1 := Subtype.ext (show a * (s (d a))⁻¹ = 1 by rw [e,sa,mul_inv_cancel])
    change σ (l a) * T (d a) = u.val
    rw [la,e,m,map_one,one_mul]
  have lx : l x.val = x := Subtype.ext (show x.val * (s (d x.val))⁻¹ = x.val by
    rw [show d x.val = 1 from x.property,map_one,inv_one,mul_one])
  change σ (l x.val) * T (d x.val) = _
  rw [lx,show d x.val = 1 from x.property,map_one,mul_one]

theorem extend_closed [TopologicalSpace B] {j : B →* G} (emb : Topology.IsClosedEmbedding j)
    (eq : d.ker = j.range) (c : Continuous d) (e : d a = frobenius)
    (h : PlaceContinuous κ.toRingHom ρ) (k : Spanning ρ v) (b : u.val v = v)
    (i : ∀ x y, j y = a*j x*a⁻¹ → u.val * ρ x = ρ y * u.val) :
    ∃ τ : Representation ℂ G V, PlaceContinuous κ.toRingHom τ ∧
      τ a = u.val ∧ ∀ x, τ (j x) = ρ x := by
  let r := j.codRestrict d.ker (fun x => eq.symm ▸ (show j x ∈ j.range from ⟨x,rfl⟩))
  have onto : Surjective r := by
    intro x
    obtain ⟨y,w⟩ := show x.val ∈ j.range by rw [← eq]; exact x.2
    exact ⟨y,Subtype.ext w⟩
  let f := (MulEquiv.ofBijective r ⟨fun _ _ p => emb.injective (congrArg Subtype.val p),onto⟩).symm
  have z (x : d.ker) : j (f x) = x.val := congrArg Subtype.val (f.symm_apply_apply x)
  have ct : Continuous f := emb.isInducing.continuous_iff.mpr
    (by rw [show j ∘ f = Subtype.val from funext z]; exact continuous_subtype_val)
  obtain ⟨τ,t,y,w⟩ := extend_cyclic (σ := pull ρ f.toMonoidHom) c e
    (h.comp ct) (Spanning.pull f.surjective k) b (fun x => i (f x) (f (MulAut.conjNormal a x)) (by rw [z,z]; rfl))
  refine ⟨τ,t,y,fun x => (w (r x)).trans ?_⟩
  exact congrArg ρ (f.apply_symm_apply x)

end CatLib.Frobenius.External.Companion.Weights
