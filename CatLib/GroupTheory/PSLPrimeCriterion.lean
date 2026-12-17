/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:42:13 +08:00
-/
module

public import CatLib.GroupTheory.PSLPrimeAffine
public import CatLib.GroupTheory.PSLPrimeCore
public import CatLib.GroupTheory.PSLPrimeLift
public import CatLib.GroupTheory.PSLPrimeField
public import CatLib.GroupTheory.PSLPrimeOrder

/-! # The Howlett–Isaacs prime tests for PSLₙ via an affine subgroup

Choose d with d < n < 2d and a prime p for which q has order d. The
multiplicative group of the degree d field extension accounts for the
entire p-part of the order. Its p-subgroup acts by dilations on the
translations. The degree bound applies to every solvable subgroup.
-/

public section
namespace CatLib.PSLPrime

open Module Subgroup
open scoped MatrixGroups commutatorElement

universe w
variable {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E] {n d r p : ℕ}

/-- Two basis vectors and their dual forms yield the two commutator
identities, so the first translation moves a coset of every solvable
subgroup of the projective group. -/
theorem translation_generators (β : Basis (Fin n) F (Space F E r))
    (e : Basis (Fin d) F E) (hd : 1 < d) :
    let π := QuotientGroup.mk' (center SL(n,F))
    ∃ (u v : E) (l : E →ₗ[F] F), l u = 0 ∧ l v = 1 ∧ π (translation β u) ≠ 1 ∧
      ∀ J : Subgroup PSL(n,F), Group.IsSolvable J →
        ∃ x : PSL(n,F) ⧸ J, π (translation β u) • x ≠ x := by
  intro π
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,hd⟩
  have ne : i ≠ j := by simp [i,j]
  have ra := translation_commutator β (a := e i) (b := e j) (l := e.coord j)
    (by simp [Basis.coord_apply, ne.symm]) (by simp [Basis.coord_apply])
  have rb := translation_commutator β (a := e j) (b := e i) (l := e.coord i)
    (by simp [Basis.coord_apply, ne]) (by simp [Basis.coord_apply])
  have nz : π (translation β (e i)) ≠ 1 := by
    intro h
    rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk'] at h
    have eq := commutatorElement_eq_one_iff_mul_comm.mpr
      (mem_center_iff.mp h (opposite β (e.coord j))).symm
    rw [eq, commutatorElement_one_left] at ra
    exact translation_ne β (e.ne_zero i) ra.symm
  refine ⟨e i,e j,e.coord j,by simp [Basis.coord_apply, ne.symm],
    by simp [Basis.coord_apply],nz,fun J sol => ?_⟩
  have a := congrArg π ra
  have b := congrArg π rb
  simp only [map_commutatorElement] at a b
  exact moves_coset J sol nz a b

/-- A nontrivial translation moving a coset for every solvable subgroup. -/
theorem translation_moves (β : Basis (Fin n) F (Space F E r))
    (e : Basis (Fin d) F E) (hd : 1 < d) :
    let π := QuotientGroup.mk' (center SL(n,F))
    ∃ u : E, π (translation β u) ≠ 1 ∧
      ∀ J : Subgroup PSL(n,F), Group.IsSolvable J →
        ∃ x : PSL(n,F) ⧸ J, π (translation β u) • x ≠ x := by
  obtain ⟨u,_,_,_,_,nz,move⟩ := translation_generators β e hd
  exact ⟨u,nz,move⟩

/-- Choose a basis with d affine coordinates, a homogeneous coordinate,
and n−d−1 fixed coordinates. -/
noncomputable def spaceBasis (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (hd : finrank F E = d) (lo : d < n) :
    Basis (Fin n) F (Space F E (n-d-1)) :=
  finBasisOfFinrankEq F _ (by
    rw [finrank_prod, finrank_prod, finrank_pi, Fintype.card_fin, finrank_self, hd]
    omega)

/-- The affine construction applies for any multiplicative order
strictly between half the dimension and the dimension. -/
theorem criterion (hd : 1 < d) (lo : d < n) (hi : n < 2*d)
    (hp : p.Prime) (cop : ¬ p ∣ Nat.card F)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ d ∣ i) :
    p ∣ Nat.card PSL(n,F) ∧ SatisfiesMp.{w} PSL(n,F) p ∧ SatisfiesCp PSL(n,F) p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨E,_,_,_,_,dim,card⟩ := exists_extension F (show 0 < d by omega)
  let β := spaceBasis F E dim lo
  let π := QuotientGroup.mk' (center SL(n,F))
  have units : ¬ p ∣ Nat.card F - 1 := by
    simpa [Nat.dvd_one, hd.ne'] using mt (ord 1).mp (show ¬ d ∣ 1 from
      fun h => hd.ne' (Nat.eq_one_of_dvd_one h))
  obtain ⟨m,hm,bound⟩ := order_bound hd lo hi hp cop ord
  have dvd := (ord d).mpr dvd_rfl
  rw [← card, ← Nat.card_units] at bound dvd
  obtain ⟨T⟩ := Sylow.nonempty (G := Eˣ) (p := p)
  obtain ⟨u,nu,move⟩ := translation_moves β (finBasisOfFinrankEq F E dim) hd
  refine affine_prime hm bound dvd T (π.comp (torus β hp units T))
    (fun x => π (translation β x)) ?_ ?_ ?_ nu move
  · rw [translation_zero, map_one]
  · intro a b
    rw [translation_add, map_mul]
  · intro t a
    rw [MonoidHom.comp_apply, ← map_mul, torus_scale, map_mul]

end CatLib.PSLPrime
