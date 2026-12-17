/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:37:08 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.OperatorCharacter
public import CatLib.AlgebraicGeometry.RationalImage

/-! # Specializing operator characters over countable fields

A closed point of a principal open first gives a character over its
residue field. If all values lie in a finitely generated subalgebra of
that field, adjoining one inverse generates the field itself.
The ordinary Nullstellensatz now suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib.OperatorSystem
open CategoryTheory MonoidalCategory OperatorFamily
set_option backward.isDefEq.respectTransparency false

universe v
variable {C : Type*} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {k : Type*} [Field k] [Linear k C] {W : ℕ → C}
  (S : OperatorSystem k W)

local notation "U" => 𝟙_ C

/-- The character of the scalar operators at a closed point, together
with generators of its residue field. -/
theorem exists_residue_character {x : OperatorFamily W (U)} (hx : x ∈ S.space _)
    (hn : ¬ IsNilpotent (scalar k W x)) :
    ∃ (K : Type v) (_ : Field K) (_ : Algebra k K) (χ : S.CharacterOver K),
      χ.eval x ≠ 0 ∧ Algebra.adjoin k (insert (χ.eval x)⁻¹ (χ.eval '' S.space (U))) = ⊤ := by
  let s := scalar k W '' S.space (U)
  let A := Algebra.adjoin k s
  have comm : s.Pairwise Commute := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _
    exact S.scalar_commute ha hb
  have := Algebra.isMulCommutative_adjoin k comm
  let : CommRing A := { (inferInstance : Ring A) with mul_comm := mul_comm' }
  let f : S.space (U) →ₗ[k] A :=
    ((scalar k W).comp (S.space _).subtype).codRestrict A.toSubmodule
      (fun v => Algebra.subset_adjoin ⟨v,v.property,rfl⟩)
  have nz : ¬ IsNilpotent (f ⟨x,hx⟩) := fun h => hn (h.map A.val)
  obtain ⟨K,field,alg,φ,ne,gen⟩ := exists_residue_away
    (k := k) (R := A) (s := Subtype.val ⁻¹' s) Algebra.adjoin_adjoin_coe_preimage nz
  obtain ⟨l,hl⟩ := (φ.toLinearMap.comp f).exists_extend
  have e (a) (ha : a ∈ S.space (U)) : l a = φ (f ⟨a,ha⟩) :=
    LinearMap.congr_fun hl ⟨a,ha⟩
  refine ⟨K,field,alg,⟨l, ?_, ?_⟩, ?_, ?_⟩
  · rw [e _ S.one, show f ⟨_, S.one⟩ = 1 from Subtype.ext (scalar_one k), map_one]
  · intro a b ha hb
    rw [e _ (S.pre (S.product ha hb) _), e _ ha, e _ hb, mul_comm (φ _) (φ _), ← map_mul]
    exact congrArg φ (Subtype.ext (scalar_mul k a b))
  · exact (e _ hx).symm ▸ ne
  · apply top_unique
    rw [← gen]
    apply Algebra.adjoin_mono
    apply Set.insert_subset
    · exact Set.mem_insert_iff.mpr (Or.inl (congrArg Inv.inv (e x hx).symm))
    · rintro _ ⟨a,⟨b,hb,eq⟩,rfl⟩
      exact Set.mem_insert_of_mem _ ⟨b,hb,(e b hb).trans (congrArg φ (Subtype.ext eq))⟩

/-- No cardinality hypothesis on the ground field is necessary once
the scalar values have a finite set of algebra generators. -/
theorem exists_character_of_finite_values [IsAlgClosed k]
    (fg : ∀ {K : Type v} [Field K] [Algebra k K] (χ : S.CharacterOver K),
      ∃ t : Set K, t.Finite ∧ ∀ a ∈ S.space (U), χ.eval a ∈ Algebra.adjoin k t)
    {x : OperatorFamily W (U)} (hx : x ∈ S.space _) (hn : ¬ IsNilpotent (scalar k W x)) :
    ∃ χ : S.Character, χ.eval x ≠ 0 := by
  obtain ⟨K,field,alg,χ,ne,gen⟩ := S.exists_residue_character hx hn
  obtain ⟨t,ht,mem⟩ := fg χ
  have eq : Algebra.adjoin k (insert (χ.eval x)⁻¹ t) = ⊤ := by
    apply top_unique
    rw [← gen]
    refine Algebra.adjoin_le (Set.insert_subset (Algebra.subset_adjoin (Set.mem_insert _ _)) ?_)
    rintro _ ⟨a,ha,rfl⟩
    exact Algebra.adjoin_mono (Set.subset_insert _ _) (mem a ha)
  let : Algebra.FiniteType k K := ⟨(ht.insert _).toFinset, by simpa using eq⟩
  obtain ⟨g,_⟩ := Affine.exists_point_of_nonempty_open k (Set.univ : Set (PrimeSpectrum K))
    isOpen_univ Set.univ_nonempty
  refine ⟨⟨g.toLinearMap.comp χ.eval, ?_, ?_⟩, (map_ne_zero_iff g g.injective).mpr ne⟩
  · simp [χ.one]
  · intro a b ha hb
    simp [χ.mul ha hb]

end CatLib.OperatorSystem
