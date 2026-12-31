/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:22:29 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.TorsionDetection

/-! # Finite order on a diagonal subgroup of finite index
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
   {b : Basis I ℂ V} {τ : Representation ℂ G V}

theorem finite_roots [Group.FG G] (f : G → ℂ) (mul : ∀ g h, f (g*h) = f g * f h)
    (one : f 1 = 1) (t : ∀ g, IsOfFinOrder (f g)) : (range f).Finite := by
  obtain ⟨S,gen,fin⟩ := Monoid.fg_iff.mp (Group.fg_iff_monoid_fg.mp (inferInstance : Group.FG G))
  let := fin.fintype
  choose r p k using fun g : S => (t g).exists_pow_eq_one
  let N := ∏ g, r g
  have hN : 0 < N := Finset.prod_pos fun g _ => p g
  refine (Polynomial.nthRootsFinset N (1:ℂ)).finite_toSet.subset ?_
  rintro _ ⟨g,rfl⟩
  apply (Polynomial.mem_nthRootsFinset hN _).mpr
  have hg : g ∈ Submonoid.closure S := by rw [gen]; trivial
  induction hg using Submonoid.closure_induction with
  | mem g hg =>
    let a : S := ⟨g,hg⟩
    obtain ⟨m,e⟩ := Finset.dvd_prod_of_mem r (Finset.mem_univ a)
    change f a ^ (∏ g, r g) = 1
    rw [e,pow_mul,k,one_pow]
  | one => rw [one,one_pow]
  | mul g a _ _ h l => rw [mul,mul_pow,h,l,one_mul]

theorem finite_diagonal [Finite I] [Group.FG G]
    (h : ∀ g i, ∃ a : ℂ, IsOfFinOrder a ∧ τ g (b i) = a • b i) :
    (range τ).Finite := by
  choose c p k using h
  have f (i : I) : (range (fun g => c g i)).Finite := by
    apply finite_roots _ _ _ (fun g => p g i)
    · intro g a
      apply smul_left_injective ℂ (b.ne_zero i)
      dsimp only
      rw [← k,map_mul,End.mul_apply,k,map_smul,k,mul_smul]
      apply smul_comm
    · apply smul_left_injective ℂ (b.ne_zero i)
      dsimp only
      rw [← k,map_one,End.one_apply,one_smul]
  have fin : (range c).Finite :=
    (Set.Finite.pi (t := fun i => range (fun g => c g i)) f).subset
      (by rintro _ ⟨g,rfl⟩ i _; exact ⟨g,rfl⟩)
  let L (x : I → ℂ) := b.constr ℂ (fun i => x i • b i)
  refine (fin.image L).subset ?_
  rintro _ ⟨g,rfl⟩
  exact ⟨_,mem_range_self g,b.ext fun i => (b.constr_basis ℂ _ i).trans (k g i).symm⟩

theorem finite_over_kernel [Finite F] (q : G →* F)
    (h : (range (τ.comp q.ker.subtype)).Finite) : (range τ).Finite := by
  choose v e using fun x : ↥(range q) => x.property
  have t : (range (τ ∘ v)).Finite := finite_range _
  refine (t.image2 (· * ·) h).subset ?_
  rintro _ ⟨g,rfl⟩
  let a : ↥(range q) := ⟨q g,mem_range_self _⟩
  have hg : (v a)⁻¹ * g ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,e]
    exact inv_mul_cancel _
  exact ⟨_,mem_range_self a,_,mem_range_self (⟨_,hg⟩ : q.ker),
    by change τ (v a) * τ ((v a)⁻¹ * g) = _; rw [← map_mul,mul_inv_cancel_left]⟩

theorem finite_lift [Finite I] [Finite F] [Group.FG G] (q : G →* F)
    (h : ∀ g, q g = 1 → ∀ i, ∃ a : ℂ, IsOfFinOrder a ∧ τ g (b i) = a • b i) :
    (range τ).Finite := by
  apply finite_over_kernel q
  have := Subgroup.finiteIndex_ker q
  exact finite_diagonal (b := b) fun g => h g g.property

end CatLib.Frobenius.Growth.Torus
