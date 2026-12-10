module

public import CatLib.GroupTheory.SubgroupAlgebraCochain
public import Mathlib.Algebra.Category.Grp.Injective
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Relative uniqueness of multiplication cochains

The cyclic quotient step in Corollary II.12 of Gai, Schafer-Nameki and Warman,
*Twin Algebras: Condensable Algebras beyond Anyons*, arXiv:2605.31602.

The ratio of two trivializations of the same associator is a multiplier α.
Agreement on N and on conjugation by H makes the lift of N normal in the
central extension defined by α. The quotient is a central extension of H/N.
If H/N is cyclic this extension is commutative, so divisible coefficients
split off. The resulting gauge restricts to the identity on N.
-/

@[expose] public section
namespace CatLib

/-- If the kernel of E → Q is central and Q is cyclic, any embedding
i : A ↪ E of a divisible abelian group has a retraction r with r ∘ i = id. -/
theorem exists_retraction_of_cyclic_of_ker_le_center
    {A E Q : Type*} [CommGroup A] [RootableBy A ℕ] [Group E] [Group Q] [IsCyclic Q]
    (p : E →* Q) (cen : p.ker ≤ Subgroup.center E)
    (i : A →* E) (hi : Function.Injective i) : ∃ r : E →* A, ∀ a, r (i a) = a := by
  let := commGroupOfCyclicCenterQuotient p cen
  let := Group.rootableByIntOfRootableByNat A
  let : DivisibleBy (Additive A) ℤ := divisibleByOfSMulRightSurj _ _ fun {_} hn x => by
    obtain ⟨y, hy⟩ := RootableBy.surjective_pow A ℤ hn x.toMul
    exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  obtain ⟨s, hs⟩ := (Module.Baer.of_divisible (Additive A)).extension_property_addMonoidHom
    (MonoidHom.toAdditive i)
    (fun _ _ h => Additive.toMul.injective (hi (congrArg Additive.toMul h)))
    (AddMonoidHom.id _)
  exact ⟨MonoidHom.toAdditive.symm s,
    fun a => congrArg Additive.toMul (DFunLike.congr_fun hs (Additive.ofMul a))⟩

/-- A normalized multiplier α : H × H → A for the trivial action,
with α(x,y)α(xy,z) = α(y,z)α(x,yz). -/
structure GroupMultiplier (H A : Type*) [Group H] [CommGroup A] where
  /-- The scalar α(x,y) in the product of two lifts. -/
  value : H → H → A
  /-- α(1,x) = 1. -/
  left (x : H) : value 1 x = 1
  /-- α(x,1) = 1. -/
  right (x : H) : value x 1 = 1
  /-- Associativity of the twisted product, or dα = 1. -/
  assoc (x y z : H) : value x y * value (x*y) z = value y z * value x (y*z)

namespace GroupMultiplier

variable {H A : Type*} [Group H] [CommGroup A] (α : GroupMultiplier H A)

/-- The central extension H ×ᵅ A, with (x,a)(y,b) = (xy,abα(x,y)). -/
@[ext] structure Extension (α : GroupMultiplier H A) where
  /-- Projection to H. -/
  base : H
  /-- Coordinate in A relative to the lift x ↦ (x,1). -/
  scalar : A

instance : Group α.Extension where
  mul x y := ⟨x.base * y.base, x.scalar * y.scalar * α.value x.base y.base⟩
  one := ⟨1, 1⟩
  inv x := ⟨x.base⁻¹, (x.scalar * α.value x.base⁻¹ x.base)⁻¹⟩
  mul_assoc x y z := by
    refine Extension.ext (mul_assoc ..) ?_
    change x.scalar * y.scalar * α.value x.base y.base * z.scalar *
        α.value (x.base * y.base) z.base =
      x.scalar * (y.scalar * z.scalar * α.value y.base z.base) *
        α.value x.base (y.base * z.base)
    rw [mul_right_comm _ (α.value _ _) z.scalar, mul_assoc _ (α.value _ _), α.assoc]
    ac_rfl
  one_mul x := by
    refine Extension.ext (one_mul _) ?_
    change 1 * x.scalar * α.value 1 x.base = x.scalar
    rw [α.left, one_mul, mul_one]
  mul_one x := by
    refine Extension.ext (mul_one _) ?_
    change x.scalar * 1 * α.value x.base 1 = x.scalar
    rw [α.right, mul_one, mul_one]
  inv_mul_cancel x := by
    refine Extension.ext (inv_mul_cancel _) ?_
    change (x.scalar * α.value x.base⁻¹ x.base)⁻¹ * x.scalar * α.value x.base⁻¹ x.base = 1
    rw [mul_assoc, inv_mul_cancel]

/-- The homomorphism (x,a) ↦ x. -/
def projection : α.Extension →* H where
  toFun := Extension.base
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The central inclusion a ↦ (1,a). -/
def scalarHom : A →* α.Extension where
  toFun a := ⟨1, a⟩
  map_one' := rfl
  map_mul' a b := by
    refine Extension.ext (one_mul _).symm ?_
    change a * b = a * b * α.value 1 1
    rw [α.left, mul_one]

/-- The canonical set-theoretic section x ↦ (x,1). -/
def lift (x : H) : α.Extension := ⟨x, 1⟩

theorem scalar_mul_lift (a : A) (x : H) : α.scalarHom a * α.lift x = ⟨x, a⟩ := by
  refine Extension.ext (one_mul _) ?_
  change a * 1 * α.value 1 x = a
  rw [α.left, mul_one, mul_one]

theorem lift_mul_lift (x y : H) :
    α.lift x * α.lift y = α.scalarHom (α.value x y) * α.lift (x*y) := by
  rw [scalar_mul_lift]
  refine Extension.ext rfl ?_
  change 1 * 1 * α.value x y = α.value x y
  rw [one_mul, one_mul]

theorem scalar_mem_center (a : A) : α.scalarHom a ∈ Subgroup.center α.Extension := by
  refine Subgroup.mem_center_iff.mpr fun x => Extension.ext ?_ ?_
  · exact (mul_one _).trans (one_mul _).symm
  · change x.scalar * a * α.value x.base 1 = a * x.scalar * α.value 1 x.base
    rw [α.left, α.right, mul_comm x.scalar]

variable (N : Subgroup H)
  (res : ∀ a b : H, a ∈ N → b ∈ N → α.value a b = 1)

/-- When α restricts to 1 on N × N, the section over N is a homomorphism. -/
def subgroupLift : N →* α.Extension where
  toFun n := α.lift n
  map_one' := rfl
  map_mul' x y := by
    rw [lift_mul_lift, res x y x.property y.property, map_one, one_mul]
    rfl

variable [N.Normal]
  (comm : ∀ x a b : H, a ∈ N → a*x = x*b → α.value a x = α.value x b)

include comm in
/-- The lift of N is normal when α(n,x) = α(x,x⁻¹nx) for n ∈ N. -/
theorem normal_range_subgroupLift : (α.subgroupLift N res).range.Normal := by
  constructor
  rintro _ ⟨n, rfl⟩ e
  let m : N := ⟨e.base * n * e.base⁻¹, Subgroup.Normal.conj_mem ‹N.Normal› _ n.property _⟩
  have em : (m : H) * e.base = e.base * n := inv_mul_cancel_right _ _
  have eq : e * α.subgroupLift N res n = α.subgroupLift N res m * e := by
    refine Extension.ext em.symm ?_
    change e.scalar * 1 * α.value e.base n = 1 * e.scalar * α.value m e.base
    rw [mul_one, one_mul, comm _ _ _ m.property em]
  exact ⟨m, by rw [eq, mul_inv_cancel_right]⟩

include res comm in
/-- A relative vanishing result for H². If α restricts to 1 on N × N and
respects conjugation on N, a cyclic quotient H/N and divisible coefficients
give α(x,y) = c(x)c(y)/c(xy) with c|N = 1. -/
theorem exists_gauge_of_cyclic_quotient [IsCyclic (H ⧸ N)] [RootableBy A ℕ] :
    ∃ c : H → A, (∀ a : H, a ∈ N → c a = 1) ∧
      ∀ a b, α.value a b * c (a*b) = c a * c b := by
  let S := (α.subgroupLift N res).range
  let : S.Normal := α.normal_range_subgroupLift N res comm
  let q := QuotientGroup.mk' S
  have qlift (x : H) (hx : x ∈ N) : q (α.lift x) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨⟨x, hx⟩, rfl⟩
  let p : α.Extension ⧸ S →* H ⧸ N :=
    QuotientGroup.lift S ((QuotientGroup.mk' N).comp α.projection) (by
      rintro _ ⟨n, rfl⟩
      exact (QuotientGroup.eq_one_iff (n : H)).mpr n.property)
  have cen : p.ker ≤ Subgroup.center (α.Extension ⧸ S) := by
    intro z hz
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective S z
    have hx : x.base ∈ N := (QuotientGroup.eq_one_iff _).mp hz
    have heq : q x = q (α.scalarHom x.scalar) := by
      have h := congrArg q (α.scalar_mul_lift x.scalar x.base)
      rw [map_mul, qlift _ hx, mul_one] at h
      exact h.symm
    change q x ∈ _
    rw [heq]
    refine Subgroup.mem_center_iff.mpr fun y => ?_
    obtain ⟨e, rfl⟩ := QuotientGroup.mk'_surjective S y
    exact (map_mul q _ _).symm.trans <| (congrArg q
      (Subgroup.mem_center_iff.mp (α.scalar_mem_center x.scalar) e)).trans (map_mul q _ _)
  have inj : Function.Injective (q.comp α.scalarHom) := by
    refine (injective_iff_map_eq_one _).mpr fun a ha => ?_
    obtain ⟨n, hn⟩ := (QuotientGroup.eq_one_iff (N := S) (α.scalarHom a)).mp ha
    exact (congrArg Extension.scalar hn).symm
  obtain ⟨r, hr⟩ := exists_retraction_of_cyclic_of_ker_le_center p cen _ inj
  refine ⟨fun x => r (q (α.lift x)),
    fun x hx => (congrArg r (qlift x hx)).trans (map_one r), ?_⟩
  intro a b
  change ∀ a, r (q (α.scalarHom a)) = a at hr
  rw [← map_mul, ← map_mul, lift_mul_lift, map_mul q, map_mul r, hr]

end GroupMultiplier

/-- Over an algebraically closed field, every unit u has an n-th root
in kˣ for n > 0. This choice of roots is local to applications. -/
@[instance_reducible] noncomputable def rootableByUnitsOfIsAlgClosed
    (k : Type*) [Field k] [IsAlgClosed k] :
    RootableBy kˣ ℕ :=
  rootableByOfPowLeftSurj _ _ fun {n} hn u => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (u : k) (Nat.pos_of_ne_zero hn)
    have hne : a ≠ 0 := by
      rintro rfl
      exact u.ne_zero (ha.symm.trans (zero_pow hn))
    refine ⟨Units.mk0 a hne, Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val]
    exact ha

namespace IsSubgroupAlgebraCochain

variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
  {H : Subgroup G} {γ ψ : H → H → A}

/-- The ratio γ/ψ of two trivializations of ω|H is a normalized multiplier
when their unit scalars agree. -/
def ratioMultiplier (hγ : IsSubgroupAlgebraCochain ω H γ)
    (hψ : IsSubgroupAlgebraCochain ω H ψ) (h1 : γ 1 1 = ψ 1 1) : GroupMultiplier H A where
  value a b := γ a b / ψ a b
  left b := by
    have h := hγ.left_unit b
    rw [h1, ← hψ.left_unit b] at h
    exact div_eq_one.mpr (mul_left_cancel h)
  right a := by
    have h := hγ.right_unit a
    rw [h1, ← hψ.right_unit a] at h
    exact div_eq_one.mpr (mul_left_cancel h)
  assoc a b c := by
    rw [div_mul_div_comm, div_mul_div_comm, hγ a b c, hψ a b c, mul_div_mul_left_eq_div]

/-- Relative uniqueness of a subgroup multiplication cochain for cyclic H/N.
If γ and ψ agree on N and give the same conjugation factors
γ(a,x)/γ(x,x⁻¹ax) for a ∈ N, then γ/ψ = δc with c|N = 1. -/
theorem exists_gauge_of_cyclic_quotient {k : Type*} [Field k] [IsAlgClosed k]
    {ω : G → G → G → kˣ} {γ ψ : H → H → kˣ}
    (hγ : IsSubgroupAlgebraCochain ω H γ) (hψ : IsSubgroupAlgebraCochain ω H ψ)
    (N : Subgroup H) [N.Normal] [IsCyclic (H ⧸ N)]
    (res : ∀ a b : H, a ∈ N → b ∈ N → γ a b = ψ a b)
    (comm : ∀ x a b : H, a ∈ N → a*x = x*b → γ a x / γ x b = ψ a x / ψ x b) :
    ∃ c : H → kˣ, (∀ a : H, a ∈ N → c a = 1) ∧
      ∀ a b, γ a b * c (a*b) = c a * c b * ψ a b := by
  let := rootableByUnitsOfIsAlgClosed k
  let α := hγ.ratioMultiplier hψ (res 1 1 N.one_mem N.one_mem)
  have hres : ∀ a b : H, a ∈ N → b ∈ N → α.value a b = 1 :=
    fun a b ha hb => div_eq_one.mpr (res a b ha hb)
  have hcomm : ∀ x a b : H, a ∈ N → a*x = x*b → α.value a x = α.value x b := by
    intro x a b ha h
    apply div_eq_div_iff_mul_eq_mul.mpr
    rw [mul_comm (γ x b)]
    exact div_eq_div_iff_mul_eq_mul.mp (comm x a b ha h)
  obtain ⟨c, hN, hc⟩ := α.exists_gauge_of_cyclic_quotient N hres hcomm
  refine ⟨c, hN, fun a b => ?_⟩
  have he := hc a b
  change γ a b / ψ a b * c (a*b) = c a * c b at he
  rwa [div_mul_eq_mul_div, div_eq_iff_eq_mul] at he

end IsSubgroupAlgebraCochain
end CatLib
