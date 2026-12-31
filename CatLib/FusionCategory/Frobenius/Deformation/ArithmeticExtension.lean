/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:18:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.AdicDescent
public import CatLib.FusionCategory.Frobenius.CyclicFrobeniusExtension

/-! # Extending a Frobenius-fixed adic system to the arithmetic group

The argument parallels CyclicFrobeniusExtension. Finite residue quotients
allow any invertible transport operator without a cyclic vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open IsLocalRing External.Companion Filter Topology
variable {D R G H : Type} [Fintype D] [DecidableEq D] [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] {d : G →* ProInt} {a : G} {U : Matrix D D R}
local notation "Fr" => External.Companion.frobenius

theorem adic_power [IsNoetherianRing R] [Finite (ResidueField R)] (u : IsUnit U) :
    ∃ T : MRep ProInt D R, Adic T ∧ T Fr = U := by
  obtain ⟨T,h,e⟩ := extend_adic ((Units.coeHom _).comp (zpowersHom _ u.unit))
  refine ⟨T,h,(e (Multiplicative.ofAdd (1 : ℤ))).trans ?_⟩
  rw [MonoidHom.comp_apply,zpowersHom_apply]
  change (Units.coeHom _) (u.unit ^ (1 : ℤ)) = U
  rw [zpow_one]
  rfl

theorem adic_conjugates {L : MRep d.ker D R} {T : MRep ProInt D R}
    (s : ProInt →ₜ* G) (h : Adic L) (c : Adic T)
    (i : ∀ x, T Fr * L x = L (MulAut.conjNormal (s Fr) x) * T Fr)
    (z : ProInt) (x : d.ker) : T z * L x = L (MulAut.conjNormal (s z) x) * T z := by
  let r := (MulAut.conjNormal (H := d.ker)).comp s.toMonoidHom
  suffices ∀ y, T z * L y = L (r z y) * T z from this x
  apply proInt_induction (C := fun w => ∀ y, T w * L y = L (r w y) * T w)
  · apply isClosed_iff_frequently.mpr
    intro w b y
    have a : Continuous (fun v => r v y) :=
      continuous_induced_rng.mpr ((s.continuous.mul continuous_const).mul s.continuous.inv)
    apply all_matrices
    intro n
    obtain ⟨v,m,t,l⟩ := (b.and_eventually
      ((c n w).and ((a.tendsto w).eventually (h n (r w y))))).exists
    have e := congrArg (level R n).mapMatrix (m y)
    rw [map_mul,map_mul] at e ⊢
    change (level R n).mapMatrix (T v) = (level R n).mapMatrix (T w) at t
    change (level R n).mapMatrix (L (r v y)) = (level R n).mapMatrix (L (r w y)) at l
    rwa [t,l] at e
  · intro y
    rw [map_one,map_one,one_mul,mul_one]
    rfl
  · intro v w p q y
    rw [map_mul,map_mul,MulAut.mul_apply,mul_assoc,q,← mul_assoc,p,mul_assoc]
  · intro w hw y
    have e := hw (r w⁻¹ y)
    rw [← MulAut.mul_apply,← map_mul,mul_inv_cancel,map_one] at e
    change T w * L (r w⁻¹ y) = L y * T w at e
    calc
      _ = T w⁻¹ * (L y * T w) * T w⁻¹ := by
        rw [mul_assoc,mul_assoc,← map_mul,mul_inv_cancel,map_one,mul_one]
      _ = _ := by rw [← e,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
  exact i


variable [IsNoetherianRing R] [Finite (ResidueField R)] [CompactSpace G] [TotallyDisconnectedSpace G]

theorem extend_kernel {L : MRep d.ker D R} (c : Continuous d) (e : d a = Fr)
    (h : Adic L) (u : IsUnit U) (i : ∀ x, U * L x = L (MulAut.conjNormal a x) * U) :
    ∃ B : MRep G D R, Adic B ∧ B a = U ∧ ∀ x : d.ker, B x.val = L x := by
  obtain ⟨T,t,m⟩ := adic_power u
  obtain ⟨s,y,q⟩ := FrobeniusExtension.section_of_lift c e
  have j := adic_conjugates s h t (by rw [m,y]; exact i)
  let l : G → d.ker := fun g => ⟨g * (s (d g))⁻¹,by
    rw [MonoidHom.mem_ker,map_mul,map_inv,q,mul_inv_cancel]⟩
  have cl : Continuous l := continuous_induced_rng.mpr
    (continuous_id.mul (s.continuous.comp c).inv)
  have mul (x v : G) : l (x*v) = l x * MulAut.conjNormal (s (d x)) (l v) := by
    apply Subtype.ext
    change x*v * (s (d (x*v)))⁻¹ = x * (s (d x))⁻¹ *
      (s (d x) * (v * (s (d v))⁻¹) * (s (d x))⁻¹)
    rw [map_mul,map_mul]
    group
  let B : MRep G D R := {
    toFun g := L (l g) * T (d g)
    map_one' := by
      have v : l 1 = 1 := Subtype.ext (show (1 : G) * (s (d 1))⁻¹ = 1 by
        rw [map_one,map_one,inv_one,one_mul])
      rw [v,map_one,map_one,map_one,one_mul]
    map_mul' x v := by
      rw [mul,map_mul,map_mul,map_mul,mul_assoc,← mul_assoc (L (MulAut.conjNormal _ _)),
        ← j,mul_assoc,mul_assoc] }
  refine ⟨B,fun n g => ?_,?_,fun x => ?_⟩
  · filter_upwards [(cl.tendsto g).eventually (h n (l g)),
      (c.tendsto g).eventually (t n (d g))] with z b r
    change (level R n).mapMatrix (L (l z) * T (d z)) = (level R n).mapMatrix (L (l g) * T (d g))
    rw [map_mul,map_mul]
    exact congrArg₂ (· * ·) b r
  · have v : l a = 1 := Subtype.ext (show a * (s (d a))⁻¹ = 1 by rw [e,y,mul_inv_cancel])
    change L (l a) * T (d a) = _
    rw [v,e,m,map_one,one_mul]
  have v : l x.val = x := Subtype.ext (show x.val * (s (d x.val))⁻¹ = x.val by
    rw [show d x.val = 1 from x.property,map_one,inv_one,mul_one])
  change L (l x.val) * T (d x.val) = _
  rw [v,show d x.val = 1 from x.property,map_one,mul_one]

theorem extend_geometric {j : H →* G} {L : MRep H D R} (emb : IsClosedEmbedding j)
    (eq : d.ker = j.range) (c : Continuous d) (e : d a = Fr)
    (h : Adic L) (u : IsUnit U) (i : ∀ x y, j y = a * j x * a⁻¹ → U * L x = L y * U) :
    ∃ B : MRep G D R, Adic B ∧ B a = U ∧ ∀ x, B (j x) = L x := by
  let r := j.codRestrict d.ker (fun x => eq.symm ▸ (show j x ∈ j.range from ⟨x,rfl⟩))
  have onto : Surjective r := by
    intro x
    obtain ⟨y,v⟩ := show x.val ∈ j.range by rw [← eq]; exact x.2
    exact ⟨y,Subtype.ext v⟩
  let f := (MulEquiv.ofBijective r ⟨fun _ _ p => emb.injective (congrArg Subtype.val p),onto⟩).symm
  have z (x : d.ker) : j (f x) = x.val := congrArg Subtype.val (f.symm_apply_apply x)
  have t : Continuous f := emb.isInducing.continuous_iff.mpr
    (by rw [show j ∘ f = Subtype.val from funext z]; exact continuous_subtype_val)
  let q : d.ker →ₜ* H := ⟨f.toMonoidHom,t⟩
  obtain ⟨B,b,y,w⟩ := extend_kernel c e (h.comp q) u
    (fun x => i (f x) (f (MulAut.conjNormal a x)) (by rw [z,z]; rfl))
  exact ⟨B,b,y,fun x => (w (r x)).trans (congrArg L (f.apply_symm_apply x))⟩
end CatLib.Frobenius.Deformation
