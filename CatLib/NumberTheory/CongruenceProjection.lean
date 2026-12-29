/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 20:42:27 +08:00
-/
module

public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic

/-! # Conductor bound for a unipotent average

The finite-group estimate in equation (3.8) of Dong–Palcoux–Plessis.
-/

@[expose] public section
noncomputable section
open scoped BigOperators MatrixGroups InnerProductSpace
namespace CatLib.CongruenceProjection
variable {N : ℕ} [NeZero N]
local notation "R" => ZMod N

/-- A unit in the kernel of reduction modulo `gcd(a,N)` is of the form `1+a*x`. -/
private theorem ker_parameter (a : R) {u : Rˣ}
    (hu : u ∈ (ZMod.unitsMap (Nat.gcd_dvd_right a.val N)).ker) :
    ∃ x : R, (u : R)=1+a*x := by
  let g := a.val.gcd N
  have hd : g ∣ N := Nat.gcd_dvd_right _ _
  have red := congrArg Units.val (MonoidHom.mem_ker.mp hu)
  change ZMod.castHom hd (ZMod g) (u : R) = 1 at red
  have zero : ZMod.castHom hd (ZMod g) ((u:R)-1) = 0 := by rw [map_sub,map_one,red,sub_self]
  have hg : g ∣ ((u:R)-1).val := by
    apply (ZMod.natCast_eq_zero_iff ..).mp
    simpa only [←map_natCast (ZMod.castHom hd (ZMod g)), ZMod.natCast_zmod_val] using zero
  obtain ⟨w,hw⟩ := hg
  use a⁻¹*w
  have eq : (u:R)-1 = (g:R)*w := by
    rw [←Nat.cast_mul, ←hw, ZMod.natCast_zmod_val]
  rw [←mul_assoc, ZMod.mul_inv_eq_gcd]
  change (u:R)=1+(g:R)*w
  rw [←eq]; ring

theorem exists_moving_parameter (χ : DirichletCharacter ℂ N) (a : R)
    (h : ¬χ.conductor ∣ a.val) :
    ∃ (u : Rˣ) (x : R), χ.toUnitHom u ≠ 1 ∧ (u:R)=1+a*x := by
  have hd := Nat.gcd_dvd_right a.val N
  have fail : ¬ (ZMod.unitsMap hd).ker ≤ χ.toUnitHom.ker := by
    intro ker
    have fac := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hd).2 ker
    exact h ((χ.conductor_dvd_of_mem_conductorSet fac).trans (Nat.gcd_dvd_left _ _))
  obtain ⟨u,hu,hm⟩ := IsConcreteLE.not_le_iff_exists.mp fail
  obtain ⟨x,hx⟩ := ker_parameter a hu
  exact ⟨u,x,hm,hx⟩

/-- Averaging a matrix coefficient over the unit orbit cancels a nontrivial
diagonal character whenever its conductor does not divide `k²t`. -/
private theorem orbit_sum_zero (χ : DirichletCharacter ℂ N) (k : ℕ) (f : R → ℂ)
    (gauss : ∀ (t x : R) (u : Rˣ), (u:R)=1+(k:R)^2*t*x →
      f (t*(u:R)) = χ u * f t)
    (t : R) (bad : ¬ χ.conductor ∣ ((k:R)^2*t).val) :
    ∑ h : Rˣ, f (t*(h:R)) = 0 := by
  obtain ⟨u,x,hu,hx⟩ := exists_moving_parameter χ _ bad
  have shift (h : Rˣ) : f (t*((h*u:Rˣ):R)) = χ u * f (t*(h:R)) := by
    rw [Units.val_mul, ←mul_assoc]
    apply gauss _ (x*(↑h⁻¹:R)) _
    rw [hx]
    congr 1
    calc
      _ = (k:R)^2*t*x*1 := by ring
      _ = _ := by rw [←h.mul_inv]; ring
  have sum_eq := Equiv.sum_comp (Equiv.mulRight u) (fun h : Rˣ => f (t*(h:R)))
  change (∑ h : Rˣ, f (t*((h*u:Rˣ):R))) = _ at sum_eq
  simp_rw [shift] at sum_eq
  rw [←Finset.mul_sum] at sum_eq
  have vanishes : (χ u-1)*(∑ h : Rˣ, f (t*(h:R)))=0 := by rw [sub_mul,one_mul,sum_eq,sub_self]
  exact (mul_eq_zero.mp vanishes).resolve_left (fun eq => hu (Units.ext (sub_eq_zero.mp eq)))

/-- The number of parameters surviving the conductor test, in a form that
does not require any divisibility of `N` by `k`. -/
private theorem conductor_count (χ : DirichletCharacter ℂ N) (k : ℕ) :
    (Finset.univ.filter (fun t : R => χ.conductor ∣ ((k:R)^2*t).val)).card *
      χ.conductor = N * χ.conductor.gcd (k^2) := by
  classical
  let c := χ.conductor
  let d := c / c.gcd (k^2)
  have hc : 0<c := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hg := Nat.gcd_dvd_left c (k^2)
  have gd : d * c.gcd (k^2) = c := Nat.div_mul_cancel hg
  have hd : 0<d := Nat.div_pos (Nat.le_of_dvd hc hg) (Nat.gcd_pos_of_pos_left _ hc)
  let : NeZero c := ⟨hc.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  have dN := (Nat.div_dvd_of_dvd hg).trans χ.conductor_dvd_level
  let π := ZMod.castHom dN (ZMod d)
  let φ := ZMod.castHom χ.conductor_dvd_level (ZMod c)
  have char (t : R) : c ∣ ((k:R)^2*t).val ↔ π t = 0 := by
    rw [←ZMod.natCast_eq_zero_iff,show (((((k:R)^2*t).val:ℕ):ZMod c))=φ ((k:R)^2*t) by
      rw [←map_natCast φ,ZMod.natCast_zmod_val]]
    rw [map_mul,map_pow,map_natCast]
    rw [←ZMod.natCast_zmod_val t, map_natCast,map_natCast, ZMod.natCast_eq_zero_iff]
    change _ ↔ c / c.gcd (k^2) ∣ t.val
    rw [←ZMod.addOrderOf_coe _ hc.ne',addOrderOf_dvd_iff_nsmul_eq_zero,nsmul_eq_mul]
    push_cast
    rw [mul_comm]
  have sets : Finset.univ.filter (fun t : R => χ.conductor ∣ ((k:R)^2*t).val)
      = Finset.univ.filter (fun t : R => t ∈ π.toAddMonoidHom.ker) := by
    ext t; simp only [Finset.mem_filter,Finset.mem_univ,true_and,AddMonoidHom.mem_ker]; exact char t
  have hcount := AddSubgroup.card_ker_mul_card_of_surjective
    (f:=π.toAddMonoidHom) (ZMod.castHom_surjective dN)
  simp only [Nat.card_eq_fintype_card,ZMod.card] at hcount
  rw [sets,←Fintype.card_subtype]
  change Fintype.card π.toAddMonoidHom.ker * c = _
  rw [←gd,←mul_assoc,hcount]

/-- A normalized sum of coefficients with the unipotent–diagonal change of
variables has modulus bounded by `gcd(c,k²)/c`. -/
theorem coefficient_bound (χ : DirichletCharacter ℂ N) (k : ℕ) (f : R → ℂ)
    (bounded : ∀ t, ‖f t‖ ≤ 1)
    (gauss : ∀ (t x : R) (u : Rˣ), (u:R)=1+(k:R)^2*t*x →
      f (t*(u:R)) = χ u * f t) :
    ‖∑ t, f t‖ / N ≤ (χ.conductor.gcd (k^2) : ℝ) / χ.conductor := by
  classical
  let M := Fintype.card Rˣ
  let good := Finset.univ.filter (fun t : R => χ.conductor ∣ ((k:R)^2*t).val)
  let g := fun t : R => ∑ h : Rˣ, f (t*(h:R))
  have shift (h : Rˣ) : ∑ t : R, f (t*(h:R)) = ∑ t : R, f t :=
    Equiv.sum_comp (Units.mulRight h) f
  have total : ∑ t, g t = (M:ℂ) * ∑ t, f t := by
    dsimp [g]
    rw [Finset.sum_comm]
    simp_rw [shift]
    simp [M,nsmul_eq_mul]
  have small : ∀ t, ‖g t‖ ≤ (M:ℝ) := by
    intro t
    calc
      _ ≤ ∑ h : Rˣ, ‖f (t*(h:R))‖ := norm_sum_le _ _
      _ ≤ ∑ _h : Rˣ, (1:ℝ) := Finset.sum_le_sum fun h _ => bounded _
      _ = _ := by simp [M]
  have restrict : (∑ t, g t) = ∑ t ∈ good, g t := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro t _ h
    exact orbit_sum_zero χ k f gauss t (by simpa [good] using h)
  have estimate : (M:ℝ) * ‖∑ t, f t‖ ≤ (M:ℝ)*good.card := calc
    _ = ‖∑ t, g t‖ := by rw [total,norm_mul]; simp
    _ ≤ ∑ t ∈ good, ‖g t‖ := by rw [restrict]; exact norm_sum_le _ _
    _ ≤ ∑ _t ∈ good, (M:ℝ) := Finset.sum_le_sum fun t _ => small t
    _ = _ := by simp [mul_comm]
  have posM : 0<(M:ℝ) := by exact_mod_cast Fintype.card_pos
  have hc : 0<(χ.conductor:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have count : (good.card:ℝ)*χ.conductor = N*(χ.conductor.gcd (k^2):ℝ) := by
    exact_mod_cast (show good.card * χ.conductor = N*χ.conductor.gcd (k^2) from conductor_count χ k)
  have less := (mul_le_mul_iff_right₀ posM).mp estimate
  apply (div_le_div_iff₀ hN hc).mpr
  exact (mul_le_mul_of_nonneg_right less hc.le).trans_eq (count.trans (mul_comm ..))

section Representation
variable {A : Type*} [CommRing A]

/-- Upper unipotent element, acting as the twist at parameter one. -/
def upper (a : A) : SL(2,A) :=
  ⟨!![1,a;0,1], by simp [Matrix.det_fin_two_of]⟩

/-- Lower unipotent element. -/
def lower (b : A) : SL(2,A) :=
  ⟨!![1,0;b,1], by simp [Matrix.det_fin_two_of]⟩

/-- The Cartan element with diagonal `u,u⁻¹`. -/
def diagonal (u : Aˣ) : SL(2,A) :=
  ⟨!![(u:A),0;0,(↑u⁻¹:A)], by simp [Matrix.det_fin_two_of]⟩

/-- The modular generator `S`. -/
def inversion (A : Type*) [CommRing A] : SL(2,A) :=
  ⟨!![0,-1;1,0], by simp [Matrix.det_fin_two_of]⟩

theorem gauss_decomposition (a b : A) (u : Aˣ) (h : (u:A)=1+a*b) :
    upper (a*(↑u⁻¹:A)) * lower (b*(u:A)) =
      lower b * diagonal u * upper (a*(↑u⁻¹:A)^2) := by
  apply Subtype.ext
  change !![1,_;0,1] * !![1,0;_,1] = !![1,0;_,1] * !![_,0;0,_] * !![1,_;0,1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · linear_combination -h + (a*b)*(u.inv_mul)
  · linear_combination -a*(↑u⁻¹:A)*(u.mul_inv)
  · linear_combination (↑u⁻¹:A)*h - (u.inv_mul) - a*b*(↑u⁻¹:A)*(u.mul_inv)

theorem lower_add (a b : A) : lower (a+b)=lower a * lower b := by
  apply Subtype.ext
  change !![1,0;_,1] = !![1,0;_,1] * !![1,0;_,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem swap_unipotents (a : A) : upper a * inversion A = inversion A * lower (-a) := by
  apply Subtype.ext
  change !![1,_;0,1] * !![0,-1;1,0] = !![0,-1;1,0] * !![1,0;_,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable (ρ : SL(2,ZMod N) →* (V ≃ₗᵢ[ℂ] V))

omit [NeZero N] in
theorem lower_coefficient (χ : DirichletCharacter ℂ N) (k : ℕ) (v w : V)
    (fixed : ∀ b : R, ρ (upper ((k:R)*b)) v = v)
    (left : ∀ b : R, ρ (upper ((k:R)*b)) w = w)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v = χ u • v)
    (t x : R) (u : Rˣ) (hu : (u:R)=1+(k:R)^2*t*x) :
    inner ℂ w (ρ (lower ((k:R)*(t*(u:R)))) v) =
      χ u * inner ℂ w (ρ (lower ((k:R)*t)) v) := by
  let a : R := (k:R)*x
  let b : R := (k:R)*t
  have G := gauss_decomposition a b u (by rw [hu]; dsimp [a,b]; ring)
  have leftFix : ρ (upper (a*(↑u⁻¹:R))) w = w := by simpa [a,mul_assoc] using left (x*(↑u⁻¹:R))
  have rightFix : ρ (upper (a*(↑u⁻¹:R)^2)) v = v := by simpa [a,mul_assoc] using fixed (x*(↑u⁻¹:R)^2)
  have eq := congrArg (fun g : SL(2,R) => ρ g v) G
  simp only [map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply,rightFix,eigen,map_smul] at eq
  rw [←mul_assoc]
  calc
    _ = inner ℂ (ρ (upper (a*(↑u⁻¹:R))) w)
        (ρ (upper (a*(↑u⁻¹:R))) (ρ (lower (b*(u:R))) v)) :=
      ((ρ _).inner_map_map ..).symm
    _ = _ := by rw [leftFix,eq,inner_smul_right]

/-- Average over the powers of the upper unipotent `U(k)`, i.e. the
orthogonal projection to its fixed vectors in a unitary representation. -/
def unipotentProjection (k : ℕ) (w : V) : V :=
  (N:ℂ)⁻¹ • ∑ t : R, ρ (upper ((k:R)*t)) w

theorem upper_mul (a b : A) : upper a * upper b = upper (a+b) := by
  apply Subtype.ext
  change !![1,_;0,1] * !![1,_;0,1] = !![1,_;0,1]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,add_comm]

/-- Powers of the upper unipotent are obtained by scaling its parameter. -/
theorem upper_pow (a : A) (n : ℕ) : upper a ^ n = upper (a*n) := by
  induction n with
  | zero =>
    apply Subtype.ext
    simp only [pow_zero,Nat.cast_zero,mul_zero]
    change (1 : Matrix _ _ A) = !![1,0;0,1]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  | succ n ih => rw [pow_succ,ih,upper_mul,Nat.cast_succ,mul_add,mul_one]

/-- Fixing a generator fixes the entire upper subgroup it generates. -/
theorem upper_fixed_all (k : ℕ) (v : V) (fixed : ρ (upper (k:R)) v = v) (t : R) :
    ρ (upper ((k:R)*t)) v = v := by
  have fixedPow (n : ℕ) : ρ ((upper (k:R))^n) v = v := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ,map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply,fixed,ih]
  simpa only [upper_pow,ZMod.natCast_zmod_val] using fixedPow t.val

/-- Average over the lower unipotents at a given level. -/
def lowerProjection (k : ℕ) (v : V) : V :=
  (N:ℂ)⁻¹ • ∑ t : R, ρ (lower ((k:R)*t)) v

theorem lowerProjection_fixed (k : ℕ) (v : V) :
    ∀ t : R, ρ (lower ((k:R)*t)) (lowerProjection ρ k v) = lowerProjection ρ k v := by
  let B := fun t : R => ρ (lower ((k:R)*t))
  have product (s t : R) : B s (B t v) = B (s+t) v := by
    simp only [B,mul_add,lower_add,map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply]
  intro s
  change B s ((N:ℂ)⁻¹ • ∑ t, B t v) = (N:ℂ)⁻¹ • ∑ t, B t v
  rw [map_smul,map_sum]
  simp_rw [product]
  rw [show (∑ t : R, B (s+t) v)=∑ t : R, B t v from
      Equiv.sum_comp (Equiv.addLeft s) (fun t => B t v)]

theorem lowerProjection_inner_of_fixed (k : ℕ) (v w : V)
    (invariant : ∀ s : R, ρ (lower ((k:R)*s)) w = w) :
    inner ℂ (lowerProjection ρ k v) w = inner ℂ v w := by
  let B := fun t : R => ρ (lower ((k:R)*t))
  have adjoint (s : R) : inner ℂ (B s v) w = inner ℂ v w := by
    calc
      _ = inner ℂ (B s v) (B s w) := by rw [invariant]
      _ = _ := (B s).inner_map_map ..
  have Nnz : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  change inner ℂ ((N:ℂ)⁻¹ • ∑ t, B t v) w = _
  rw [inner_smul_left,sum_inner]
  simp_rw [adjoint]
  simp [ZMod.card,nsmul_eq_mul,Nnz]

theorem unipotentProjection_inversion (k : ℕ) (v : V) :
    unipotentProjection ρ k (ρ (inversion R) v) = ρ (inversion R) (lowerProjection ρ k v) := by
  let B := fun t : R => ρ (lower ((k:R)*t))
  have rotate (t : R) : ρ (upper ((k:R)*t)) (ρ (inversion R) v) =
      ρ (inversion R) (B (-t) v) := by
    dsimp [B]
    rw [mul_neg]
    have h := congrArg (fun g : SL(2,ZMod N) => ρ g v) (swap_unipotents ((k:R)*t))
    simpa only [map_mul,LinearIsometryEquiv.coe_mul,Function.comp_apply] using h
  change (N:ℂ)⁻¹ • ∑ t : R, ρ (upper ((k:R)*t)) (ρ (inversion R) v) =
    ρ (inversion R) ((N:ℂ)⁻¹ • ∑ t : R, B t v)
  rw [map_smul,map_sum]
  simp_rw [rotate]
  congr 1
  exact Equiv.sum_comp (Equiv.neg R) (fun t => ρ (inversion R) (B t v))

/-- Equation (3.8). In a unitary representation of `SL₂(ℤ/N)`, assume a
unit vector is fixed by `U(k)` and the diagonal subgroup acts on it by
`χ`. Its rotated vector has squared projected norm at most `gcd(c,k²)/c`. -/
theorem projected_norm_sq_le (χ : DirichletCharacter ℂ N) (k : ℕ) (v : V)
    (unit : ‖v‖=1) (fixed : ρ (upper (k:R)) v = v)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v = χ u • v) :
    ‖unipotentProjection ρ k (ρ (inversion R) v)‖^2 ≤
      (χ.conductor.gcd (k^2):ℝ) / χ.conductor := by
  classical
  let B := fun t : R => ρ (lower ((k:R)*t))
  let w := lowerProjection ρ k v
  let f := fun t : R => inner ℂ v (B t v)
  have bound := coefficient_bound χ k f
    (fun t => (norm_inner_le_norm v (B t v)).trans_eq (by simp [unit]))
    (lower_coefficient ρ χ k v v (upper_fixed_all ρ k v fixed) (upper_fixed_all ρ k v fixed) eigen)
  have gram : (‖w‖:ℂ)^2 = (N:ℂ)⁻¹ * ∑ t, f t :=
    calc
      _ = inner ℂ w w := (inner_self_eq_norm_sq_to_K w).symm
      _ = inner ℂ v w := lowerProjection_inner_of_fixed ρ k v w (lowerProjection_fixed ρ k v)
      _ = _ := by dsimp only [w,f,lowerProjection]; rw [inner_smul_right,inner_sum]
  have normEq : ‖w‖^2 = ‖∑ t, f t‖ / N := by
    have h := congrArg norm gram
    simpa [norm_mul,div_eq_inv_mul] using h
  rw [unipotentProjection_inversion,LinearIsometryEquiv.norm_map]
  rw [show ‖lowerProjection ρ k v‖^2 = _ from normEq]
  exact bound

/-- The conductor estimate for an eigenvector of arbitrary norm. -/
theorem projected_norm_sq_le_mul (χ : DirichletCharacter ℂ N) (k : ℕ) (v : V)
    (fixed : ρ (upper (k:R)) v = v)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v = χ u • v) :
    ‖unipotentProjection ρ k (ρ (inversion R) v)‖^2 ≤
      ‖v‖^2 * ((χ.conductor.gcd (k^2):ℝ) / χ.conductor) := by
  by_cases zero : v=0
  · simp [zero,unipotentProjection]
  let a : ℂ := (‖v‖:ℂ)⁻¹
  have npos := norm_pos_iff.mpr zero
  have normA : ‖a‖=‖v‖⁻¹ := by simp [a]
  have one : ‖a • v‖=1 := by rw [norm_smul,normA,inv_mul_cancel₀ npos.ne']
  have bound := projected_norm_sq_le ρ χ k (a • v) one
    (by rw [map_smul,fixed]) (fun u => by rw [map_smul,eigen,smul_comm])
  have linear (w : V) : unipotentProjection ρ k (a • w)=a • unipotentProjection ρ k w := by
    simp only [unipotentProjection,map_smul,←Finset.smul_sum]
    exact smul_comm ..
  rw [map_smul,linear,norm_smul,normA,mul_pow,inv_pow,←div_eq_inv_mul] at bound
  exact ((div_le_iff₀ (sq_pos_of_pos npos)).mp bound).trans_eq (mul_comm ..)

/-- Pairing with a fixed vector is unchanged by the unipotent average. -/
theorem inner_unipotentProjection_of_fixed (k : ℕ) (w z : V) (fixed : ρ (upper (k:R)) w=w) :
    inner ℂ w (unipotentProjection ρ k z)=inner ℂ w z := by
  have term (t : R) : inner ℂ w (ρ (upper ((k:R)*t)) z)=inner ℂ w z := by
    have left := upper_fixed_all ρ k w fixed t
    calc
      _ = inner ℂ (ρ (upper ((k:R)*t)) w) (ρ (upper ((k:R)*t)) z) := by rw [left]
      _ = _ := (ρ _).inner_map_map ..
  rw [unipotentProjection,inner_smul_right,inner_sum]
  simp [term,ZMod.card,nsmul_eq_mul,NeZero.ne N]

/-- A two-vector bound for the modular inversion coefficient. Both vectors
may have arbitrary norm. Only the input is required to be a diagonal
eigenvector. -/
theorem inversion_coefficient_sq_le (χ : DirichletCharacter ℂ N) (k : ℕ) (v w : V)
    (fixedV : ρ (upper (k:R)) v=v) (fixedW : ρ (upper (k:R)) w=w)
    (eigen : ∀ u : Rˣ, ρ (diagonal u) v=χ u • v) :
    ‖inner ℂ w (ρ (inversion R) v)‖^2 ≤
      ‖w‖^2 * (‖v‖^2 * ((χ.conductor.gcd (k^2):ℝ) / χ.conductor)) := by
  let z := unipotentProjection ρ k (ρ (inversion R) v)
  rw [←inner_unipotentProjection_of_fixed ρ k w _ fixedW]
  have cs := norm_inner_le_norm (𝕜 := ℂ) w z
  calc
    _ ≤ (‖w‖*‖z‖)^2 := pow_le_pow_left₀ (norm_nonneg _) cs 2
    _ = ‖w‖^2 * ‖z‖^2 := mul_pow ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (projected_norm_sq_le_mul ρ χ k v fixedV eigen) (sq_nonneg _)

end Representation
end CatLib.CongruenceProjection
