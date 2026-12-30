/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:59:02 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.RootLattice
public import CatLib.HopfAlgebra.Quantum.DividedPowerStraighteningIntegral

/-! # Integral Verma vacuum coefficients

For an arbitrary integral highest weight the lowering divided powers generate
a Laurent polynomial lattice in the generic Verma module. The shifted toral
binomials preserve each weight line of this lattice by a two-sided Pascal
recurrence. Straightening then proves stability under all raising divided powers,
including those whose factorial denominator vanishes after specialization.
-/

noncomputable section
namespace CatLib.QuantumGroup.Lusztig
open LaurentPolynomial (T)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 150000

variable {k ι : Type*} [Field k] (D : Datum k ι) (x : ι → ℤ)
local notation "G" => generic D
local notation "L" => Datum.rootLattice G
local notation "V" => VermaModule L (CartanDatum.weight (Datum.toCartanDatum G) x)
local notation "vac" => vermaVac L (CartanDatum.weight (Datum.toCartanDatum G) x)
local notation "coeff" => vacFun L (CartanDatum.weight (Datum.toCartanDatum G) x)
local notation "act" => LatticeDatum.ofRoot L
local notation "inc" => algebraMap Coeff Frac

private inductive DivWord : V → Prop
  | top : DivWord vac
  | lower (j : ι) (b : ℕ) {m : V} : DivWord m → DivWord (act (divided D .neg j b) • m)

private inductive IntegralWord : V → Prop
  | word {m : V} : DivWord D x m → IntegralWord m
  | add {m p : V} : IntegralWord m → IntegralWord p → IntegralWord (m+p)
  | scale (c : Coeff) {m : V} : IntegralWord m → IntegralWord (inc c • m)

variable {D x} {m p : VermaModule (generic D).rootLattice ((generic D).weight x)}

private theorem vac_weight (i : ι) : act (K G i) • vac = weight ((G).param i) (x i) • vac := by
  rw [LatticeDatum.ofRoot_K, K_smul_vermaVac, LatticeDatum.weight_rootLattice_root,
    zpow_mul, zpow_natCast]
  rfl

private theorem DivWord.weighted (h : DivWord D x m) (i : ι) :
    ∃ a : ℤ, act (K G i) • m = weight ((G).param i) a • m := by
  induction h with
  | top => exact ⟨x i, vac_weight i⟩
  | @lower j b m h ih =>
    obtain ⟨a,ha⟩ := ih
    have shift (n : ℕ) :
        act (K G i) • (act (F G j) ^ n • m) =
          weight ((G).param i) (n * (-D.A i j) + a) • (act (F G j) ^ n • m) := by
      induction n with
      | zero => simpa using ha
      | succ n hn =>
        have e := K_mul_F G i j
        rw [Datum.w_inv, weight_inv] at e
        rw [pow_succ', mul_smul, ← mul_smul (act (K G i)), ← map_mul, e,
          map_smul, map_mul, smul_assoc, mul_smul, hn, smul_comm (act (F G j)),
          smul_smul, ← weight_add, Nat.cast_succ, add_mul, one_mul, add_comm (_ * _) (-D.A i j),
          add_assoc]
        rfl
    refine ⟨b * (-D.A i j) + a, ?_⟩
    rw [divided, root, map_smul, map_pow, smul_assoc, smul_comm (act (K G i)), shift,
      smul_comm]

private theorem DivWord.ordinary (h : DivWord D x m) :
    ∃ (w : List ι) (a : Frac), m = a • ((w.map (L).lowering).prod • vac) := by
  induction h with
  | top => exact ⟨[],1,by simp⟩
  | lower j b _ ih =>
    obtain ⟨w,a,rfl⟩ := ih
    refine ⟨List.replicate b j ++ w, (quantumFactorial ((G).param j) b)⁻¹ * a, ?_⟩
    rw [divided, root, map_smul, map_pow, smul_assoc, smul_comm (_ ^ _), smul_smul,
      List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, mul_smul (_ ^ _)]

private theorem DivWord.lower_zero (h : DivWord D x m) (j : ι) (b : ℕ) :
    coeff (act (divided D .neg j (b+1)) • m) = 0 := by
  obtain ⟨w,a,rfl⟩ := h.ordinary
  rw [divided, root, map_smul act, map_pow act, smul_assoc, smul_comm (_ ^ _),
    map_smul, map_smul]
  have e := VermaModule.vacFun_prod_F_smul_vermaVac L ((G).weight x) j
    (List.replicate b j ++ w)
  rw [List.map_cons, List.map_append, List.map_replicate, List.prod_cons,
    List.prod_append, List.prod_replicate, ← mul_assoc, ← pow_succ', mul_smul] at e
  change _ • (a • coeff ((L).lowering j ^ (b+1) • _)) = 0
  rw [e, smul_zero, smul_zero]

private theorem DivWord.integral (h : DivWord D x m) :
    ∃ c : Coeff, inc c = coeff m := by
  induction h with
  | top => exact ⟨1, by rw [map_one, vacFun_vermaVac]⟩
  | @lower j b m h ih =>
    cases b with
    | zero =>
      rw [divided_zero, map_one, one_smul]
      exact ih
    | succ b =>
      exact ⟨0, by rw [map_zero, h.lower_zero]⟩

namespace IntegralWord
private theorem zero : IntegralWord D x 0 := by
  simpa using scale 0 (word (DivWord.top (D := D) (x := x)))

private theorem sub (h : IntegralWord D x m) (g : IntegralWord D x p) :
    IntegralWord D x (m-p) := by
  simpa only [map_neg, map_one, neg_one_smul, sub_eq_add_neg] using h.add (scale (-1) g)

private theorem sum (s : Finset ℕ) (f : ℕ → V) (h : ∀ i ∈ s, IntegralWord D x (f i)) :
    IntegralWord D x (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem weighted_scale (h : IntegralWord D x m) (i : ι) (a : ℤ) :
    IntegralWord D x (weight ((G).param i) a • m) := by
  have z := h.scale (T (D.d i * a))
  rw [map_local_weight _ _ generic_weight] at z
  exact z

private theorem integral (h : IntegralWord D x m) :
    ∃ c : Coeff, inc c = coeff m := by
  induction h with
  | word h => exact h.integral
  | add _ _ h g =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := g
    exact ⟨a+b, by rw [map_add, ha, hb, map_add]⟩
  | scale c _ h =>
    obtain ⟨a,ha⟩ := h
    exact ⟨c*a, by rw [map_mul, ha, map_smul, smul_eq_mul]⟩

private theorem lower_zero (h : IntegralWord D x m) (i : ι) (a : ℕ) :
    coeff (act (divided D .neg i (a+1)) • m) = 0 := by
  induction h with
  | word h => exact h.lower_zero i a
  | add _ _ h g => rw [smul_add, map_add, h, g, add_zero]
  | scale c _ h => rw [smul_comm, map_smul, h, smul_zero]

private theorem left_weight (h : IntegralWord D x m) (i : ι) :
    coeff (act (K G i) • m) = weight ((G).param i) (x i) * coeff m := by
  induction h with
  | word h =>
    induction h with
    | top => rw [vac_weight, map_smul, smul_eq_mul]
    | lower j b h ih =>
      cases b with
      | zero => rw [divided_zero, map_one, one_smul]; exact ih
      | succ b =>
        obtain ⟨a,ha⟩ := (h.lower j (b+1)).weighted i
        rw [ha, map_smul, h.lower_zero, smul_zero, mul_zero]
  | add _ _ h g => rw [smul_add, map_add, h, g, map_add, mul_add]
  | scale c _ h => rw [smul_comm, map_smul, h, map_smul, mul_smul_comm]

private theorem lower (h : IntegralWord D x m) (i : ι) (a : ℕ) :
    IntegralWord D x (act (divided D .neg i a) • m) := by
  induction h with
  | word h => exact word (h.lower i a)
  | add _ _ h g => rw [smul_add]; exact h.add g
  | scale c _ h => rw [smul_comm]; exact h.scale c

private theorem inv_action (i : ι) (a : ℤ)
    (ha : act (K G i) • m = weight ((G).param i) a • m) :
    act (Kinv G i) • m = weight ((G).param i) (-a) • m := by
  calc
    _ = act (Kinv G i) • (weight ((G).param i) (-a) • weight ((G).param i) a • m) := by
          rw [smul_smul, ← weight_add, neg_add_cancel, weight_zero, one_smul]
    _ = _ := by rw [← ha, smul_comm, ← mul_smul, ← map_mul, Kinv_mul_K, map_one, one_smul]

private theorem torus_action (h : IntegralWord D x m) (i : ι) :
    IntegralWord D x (act (K G i) • m) ∧ IntegralWord D x (act (Kinv G i) • m) := by
  induction h with
  | word h =>
    obtain ⟨a,ha⟩ := h.weighted i
    rw [ha]
    refine ⟨(word h).weighted_scale i a, ?_⟩
    rw [inv_action i a ha]
    exact (word h).weighted_scale i (-a)
  | add _ _ h g => rw [smul_add, smul_add]; exact ⟨h.1.add g.1,h.2.add g.2⟩
  | scale c _ h =>
    rw [smul_comm, smul_comm (act (Kinv G i))]
    exact ⟨h.1.scale c,h.2.scale c⟩

private theorem normalized (i : ι) (a : ℤ)
    (ha : act (K G i) • m = weight ((G).param i) a • m) (r : ℕ) :
    act (genericBinomial D i (-a) (r+1)) • m = 0 := by
  have hv := inv_action i a ha
  induction r with
  | zero =>
    rw [genericBinomial, genericBinomial_zero, mul_one, Nat.cast_zero, sub_zero, map_smul,
      smul_assoc, cartanFactor, map_smul, map_sub, map_smul, map_smul, smul_assoc, sub_smul,
      smul_assoc, smul_assoc, ha, hv, smul_smul (weight _ _), smul_smul (weight _ _), ← weight_add, ← weight_add,
      neg_neg, neg_add_cancel, add_neg_cancel, sub_self, smul_zero, smul_zero]
  | succ r hr =>
    rw [genericBinomial, map_smul, map_mul, smul_assoc, mul_smul, hr, smul_zero, smul_zero]

private theorem binomial_word (h : DivWord D x m) (i : ι) (c : ℤ) (t : ℕ) :
    IntegralWord D x (act (genericBinomial D i c t) • m) := by
  obtain ⟨a,ha⟩ := h.weighted i
  induction t generalizing c with
  | zero => rw [genericBinomial_zero, map_one, one_smul]; exact word h
  | succ t ih =>
    have term (z : ℤ) :=
      ((ih z).torus_action i).2.weighted_scale i (t-z)
    obtain ⟨z,rfl⟩ : ∃ z : ℤ, c = -a + z := ⟨a+c, by omega⟩
    induction z with
    | zero => rw [add_zero, normalized i a ha]; exact zero
    | succ z hz =>
      rw [← add_assoc, genericBinomial_step, map_add, map_smul, map_smul, map_mul, add_smul,
        smul_assoc, smul_assoc, mul_smul]
      exact (hz.weighted_scale i _).add (term _)
    | pred z hz =>
      let b := -a + (-(z : ℤ) - 1)
      have hb : b+1 = -a + -(z : ℤ) := by unfold b; omega
      rw [← hb, genericBinomial_step, map_add, map_smul, map_smul, map_mul, add_smul,
        smul_assoc, smul_assoc, mul_smul] at hz
      have hz' := (hz.sub (term b)).weighted_scale i (-(t+1 : ℤ))
      rw [add_sub_cancel_right, smul_smul, ← weight_add, neg_add_cancel,
        weight_zero, one_smul] at hz'
      exact hz'

private theorem binomial (h : IntegralWord D x m) (i : ι) (c : ℤ) (t : ℕ) :
    IntegralWord D x (act (genericBinomial D i c t) • m) := by
  induction h with
  | word h => exact binomial_word h i c t
  | add _ _ h g => rw [smul_add]; exact h.add g
  | scale c _ h => rw [smul_comm]; exact h.scale c

private theorem raise_word (h : DivWord D x m) (i : ι) (a : ℕ) :
    IntegralWord D x (act (divided D .pos i a) • m) := by
  induction h generalizing a with
  | top =>
    cases a with
    | zero => rw [divided_zero, map_one, one_smul]; exact word (.top (D := D) (x := x))
    | succ a =>
      rw [divided, root, map_smul, map_pow, smul_assoc, pow_succ, mul_smul,
        E_smul_vermaVac, smul_zero, smul_zero]
      exact zero
  | lower j b _ ih =>
    rw [← mul_smul, ← map_mul]
    by_cases e : i = j
    · subst j
      rw [divided_straightening, map_sum, Finset.sum_smul]
      apply sum
      intro r _
      rw [map_mul, map_mul, mul_smul, mul_smul]
      exact ((ih (a-r)).binomial i _ _).lower i _
    · have comm : Commute (divided D .pos i a) (divided D .neg j b) :=
        (((show Commute (E G i) (F G j) from E_mul_F G e).pow_pow a b).smul_left
          (quantumFactorial ((G).param i) a)⁻¹).smul_right _
      rw [comm.eq, map_mul, mul_smul]
      exact (ih a).lower j b

private theorem raise (h : IntegralWord D x m) (i : ι) (a : ℕ) :
    IntegralWord D x (act (divided D .pos i a) • m) := by
  induction h with
  | word h => exact raise_word h i a
  | add _ _ h g => rw [smul_add]; exact h.add g
  | scale c _ h => rw [smul_comm]; exact h.scale c

private theorem action (h : IntegralWord D x m) {u : U G} (hu : u ∈ Lusztig.integral D) :
    IntegralWord D x (act u • m) := by
  induction hu using Algebra.adjoin_induction generalizing m with
  | mem u hu =>
    rcases hu with ⟨s,i,a,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
    · cases s with
      | pos => exact h.raise i a
      | neg => exact h.lower i a
    · exact (h.torus_action i).1
    · exact (h.torus_action i).2
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, ← IsScalarTower.algebraMap_smul Frac c (1 : U G),
      map_smul, map_one, smul_assoc, one_smul]
    exact h.scale c
  | add u v _ _ hu hv =>
    rw [map_add, add_smul]
    exact (hu h).add (hv h)
  | mul u v _ _ hu hv =>
    rw [map_mul, mul_smul]
    exact hu (hv h)

end IntegralWord

variable (D x)

/-- A highest-weight matrix coefficient on the integral form has Laurent
polynomial values for every integral weight. -/
public theorem vermaCoefficient_integral (u : integral D) :
    ∃ c : Coeff, inc c = coeff (act u.val • vac) :=
  ((IntegralWord.word (DivWord.top (D := D) (x := x))).action u.property).integral


private theorem diagonal_binomial (i : ι) (t : ℕ) (c : ℤ) (hc : x i + c = t) :
    act (genericBinomial D i c t) • vac = vac := by
  have ha := vac_weight (D := D) (x := x) i
  have hv := IntegralWord.inv_action i (x i) ha
  induction t generalizing c with
  | zero => rw [genericBinomial_zero, map_one, one_smul]
  | succ t ih =>
    have nz : quantumInteger Frac ((G).param i) (t+1 : ℕ) ≠ 0 :=
      integer_ne_zero (D.pos i) (Nat.succ_pos _)
    apply smul_right_injective _ nz
    dsimp only
    rw [← smul_assoc, ← map_smul act, genericBinomial_first, map_mul, mul_smul,
      ih (c-1) (by omega), cartanFactor, map_smul, map_sub, map_smul, map_smul,
      smul_assoc, sub_smul, smul_assoc, smul_assoc, ha, hv, smul_smul, smul_smul (weight _ _),
      ← weight_add, ← weight_add, ← sub_smul, smul_smul, quantumInteger,
      ← weight_eq, ← weight_eq, div_eq_inv_mul, add_comm c, hc, ← neg_add, add_comm c, hc]
    rfl

private theorem genericBinomial_vac_scalar (i : ι) (c : ℤ) (t : ℕ) :
    ∃ z : Frac, act (genericBinomial D i c t) • vac = z • vac := by
  have ha := vac_weight (D := D) (x := x) i
  have hv := IntegralWord.inv_action i (x i) ha
  induction t with
  | zero => exact ⟨1,by rw [genericBinomial_zero,map_one,one_smul,one_smul]⟩
  | succ t ih =>
    obtain ⟨z,hz⟩ := ih
    rw [genericBinomial,map_smul act,map_mul act,smul_assoc,mul_smul,hz,
      smul_comm (act _),cartanFactor,map_smul act,map_sub act,map_smul act,map_smul act,
      smul_assoc,sub_smul,smul_assoc,smul_assoc,ha,hv,smul_smul (weight _ _),smul_smul (weight _ _),
      ← sub_smul,smul_smul,smul_smul,smul_smul]
    exact ⟨_,rfl⟩

/-- A single integral vacuum coefficient specializes with the full toral
character and retains every relation annihilating all of its translates. -/
public theorem exists_vermaCoefficient_transfer :
    ∃ f : Specialized D →ₗ[k] k, f 1 = 1 ∧
      (∀ (u : Specialized D) (i : ι),
      f (u * specialize D (torus D i)) = weight (D.param i) (x i) * f u) ∧
      (∀ (u : Specialized D) (i : ι),
      f (specialize D (torus D i) * u) = weight (D.param i) (x i) * f u) ∧
      (∀ (u : Specialized D) i a, f (u * dp D .pos i (a+1)) = 0) ∧
      (∀ (u : Specialized D) i a, f (dp D .neg i (a+1) * u) = 0) ∧
      (∀ i t, x i = (t : ℕ) → f (toralBinomial D i 0 t) = 1) ∧
      (∀ (u : Specialized D) i t, f (u * toralBinomial D i (-x i) (t+1)) = 0) ∧
      (∀ (u : Specialized D) i c t,
        f (u * toralBinomial D i c t) = f (toralBinomial D i c t) * f u) ∧
      (∀ r : integral D, (∀ u : integral D, coeff (act (u.val * r.val) • vac) = 0) →
        ∀ y : Specialized D, f (y * specialize D r) = 0) := by
  choose v hv using vermaCoefficient_integral D x
  have inj := IsFractionRing.injective Coeff Frac
  have h1 : v 1 = 1 := by
    apply inj
    rw [hv, Subalgebra.coe_one, map_one, one_smul, vacFun_vermaVac, map_one]
  have ht (u : integral D) (i : ι) :
      v (u * torus D i) = T (D.d i * x i) * v u := by
    apply inj
    rw [hv, Subalgebra.coe_mul, map_mul act, mul_smul]
    change coeff (act u.val • act (K G i) • vac) = _
    rw [LatticeDatum.ofRoot_K, K_smul_vermaVac, LatticeDatum.weight_rootLattice_root,
      zpow_mul, zpow_natCast, smul_comm (act u.val), map_smul, smul_eq_mul, map_mul,
      map_local_weight _ _ generic_weight, hv]
    rfl
  have hleft (u : integral D) (i : ι) :
      v (torus D i * u) = T (D.d i * x i) * v u := by
    apply inj
    rw [hv, Subalgebra.coe_mul, map_mul act, mul_smul, map_mul,
      map_local_weight _ _ generic_weight, hv]
    exact ((IntegralWord.word (DivWord.top (D := D) (x := x))).action u.property).left_weight i
  let := (eval D.q).toAlgebra
  let v' : integral D →ₗ[Coeff] k :=
    { toFun := fun u => eval D.q (v u)
      map_add' := fun u w => by
        have e : v (u+w) = v u + v w := by
          apply inj
          rw [hv, Subalgebra.coe_add, map_add act, add_smul, map_add, map_add, hv, hv]
        rw [e, map_add]
      map_smul' := fun c u => by
        have e : v (c • u) = c * v u := by
          apply inj
          rw [hv, Subalgebra.coe_smul, ← IsScalarTower.algebraMap_smul Frac c u.val,
            map_smul act, smul_assoc, map_smul, smul_eq_mul, map_mul, hv]
        rw [e, map_mul]
        rfl }
  let f : Specialized D →ₗ[k] k := LinearMap.liftBaseChange k v'
  have hf (u : integral D) : f (specialize D u) = eval D.q (v u) :=
    (LinearMap.liftBaseChange_tmul k v' (1 : k) u).trans (one_smul k _)
  have transfer (r : integral D) (hr : ∀ u : integral D, coeff (act (u.val * r.val) • vac) = 0)
      (y : Specialized D) : f (y * specialize D r) = 0 := by
    induction y using specialized_induction D with
    | of_integral u =>
      rw [← map_mul,hf,show v (u*r) = 0 by
        apply inj
        rw [hv, Subalgebra.coe_mul,hr,map_zero],map_zero]
    | add _ _ h g => rw [add_mul, map_add, h, g, add_zero]
    | smul _ _ h => rw [smul_mul_assoc, map_smul, h, smul_zero]
  refine ⟨f, ?_, fun u i => ?_, fun u i => ?_, fun u i a => ?_, fun u i a => ?_,
    fun i t ht => ?_, fun u i t => ?_, fun u i c t => ?_, transfer⟩
  · simpa only [map_one, h1] using hf 1
  · induction u using specialized_induction D with
    | of_integral u =>
      rw [← map_mul, hf, ht, map_mul, map_local_weight _ _ (eval_weight _), hf]
      rfl
    | add u w hu hw => rw [add_mul, map_add, hu, hw, map_add, mul_add]
    | smul c u hu => rw [smul_mul_assoc, map_smul, hu, map_smul, mul_smul_comm]
  · induction u using specialized_induction D with
    | of_integral u =>
      rw [← map_mul, hf, hleft, map_mul, map_local_weight _ _ (eval_weight _), hf]
      rfl
    | add u w hu hw => rw [mul_add, map_add, hu, hw, map_add, mul_add]
    | smul c u hu => rw [mul_smul_comm, map_smul, hu, map_smul, mul_smul_comm]
  · refine transfer (power D .pos i (a+1)) (fun y => ?_) u
    change coeff (act (y.val * divided D .pos i (a+1)) • vac) = _
    rw [map_mul act,mul_smul,divided,root,map_smul act,map_pow act,smul_assoc,pow_succ,
      mul_smul,E_smul_vermaVac,smul_zero,smul_zero,smul_zero,map_zero]
  · induction u using specialized_induction D with
    | of_integral u =>
      rw [dp, ← map_mul, hf]
      suffices v (power D .neg i (a+1) * u) = 0 by rw [this, map_zero]
      apply inj
      rw [hv, Subalgebra.coe_mul, map_mul act, mul_smul, map_zero]
      exact ((IntegralWord.word (DivWord.top (D := D) (x := x))).action
        u.property).lower_zero i a
    | add _ _ h g => rw [mul_add, map_add, h, g, add_zero]
    | smul _ _ h => rw [mul_smul_comm, map_smul, h, smul_zero]
  · rw [toralBinomial, hf]
    suffices v (integralBinomial D i 0 t) = 1 by rw [this, map_one]
    apply inj
    rw [hv, map_one]
    change coeff (act (genericBinomial D i 0 t) • vac) = _
    rw [diagonal_binomial D x i t 0 (by omega), vacFun_vermaVac]
  · refine transfer (integralBinomial D i (-x i) (t+1)) (fun y => ?_) u
    change coeff (act (y.val * genericBinomial D i (-x i) (t+1)) • vac) = _
    rw [map_mul act,mul_smul,IntegralWord.normalized i (x i) (vac_weight i),smul_zero,map_zero]
  · induction u using specialized_induction D with
    | of_integral u =>
      obtain ⟨z,hz⟩ := genericBinomial_vac_scalar D x i c t
      have e : v (u * integralBinomial D i c t) = v (integralBinomial D i c t) * v u := by
        apply inj
        rw [hv,Subalgebra.coe_mul,map_mul act,mul_smul,map_mul,hv,hv]
        change coeff (act u.val • act (genericBinomial D i c t) • vac) =
          coeff (act (genericBinomial D i c t) • vac) * _
        rw [hz,smul_comm (act u.val),map_smul _ z,map_smul _ z,vacFun_vermaVac,smul_eq_mul,
          smul_eq_mul,mul_one]
      rw [toralBinomial,← map_mul,hf,e,map_mul,hf,hf]
    | add u w hu hw => rw [add_mul,map_add,hu,hw,map_add,mul_add]
    | smul c u hu => rw [smul_mul_assoc,map_smul,hu,map_smul,mul_smul_comm]

/-- The integral highest-weight coefficient specializes at every admissible
parameter. Its right torus character records the original weight. -/
public theorem exists_vermaCoefficient_full :
    ∃ f : Specialized D →ₗ[k] k, f 1 = 1 ∧
      (∀ (u : Specialized D) (i : ι),
      f (u * specialize D (torus D i)) = weight (D.param i) (x i) * f u) ∧
      (∀ (u : Specialized D) (i : ι),
      f (specialize D (torus D i) * u) = weight (D.param i) (x i) * f u) ∧
      (∀ (u : Specialized D) i a, f (u * dp D .pos i (a+1)) = 0) ∧
      (∀ (u : Specialized D) i a, f (dp D .neg i (a+1) * u) = 0) ∧
      (∀ i t, x i = (t : ℕ) → f (toralBinomial D i 0 t) = 1) := by
  obtain ⟨f,h1,hk,ht,he,hf,hb,_⟩ := exists_vermaCoefficient_transfer D x
  exact ⟨f,h1,hk,ht,he,hf,hb⟩

public theorem exists_vermaCoefficient :
    ∃ f : Specialized D →ₗ[k] k, f 1 = 1 ∧ ∀ (u : Specialized D) (i : ι),
      f (u * specialize D (torus D i)) = weight (D.param i) (x i) * f u := by
  obtain ⟨f,h1,ht,_⟩ := exists_vermaCoefficient_full D x
  exact ⟨f,h1,ht⟩

end CatLib.QuantumGroup.Lusztig
