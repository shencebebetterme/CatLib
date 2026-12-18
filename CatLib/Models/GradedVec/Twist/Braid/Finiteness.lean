/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:59:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.Braid.Action
public import CatLib.CategoryTheory.Monoidal.BraidImage
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport
public import CatLib.Models.GradedVec.Twist.Gauge

/-! # Braid images of twisted doubles of finite groups -/

@[expose] public section
noncomputable section
namespace CatLib.TwistedBraid
open CategoryTheory MonoidalCategory BraidedCategory GradedVec TwistedGradedVec ArtinBraid
set_option backward.isDefEq.respectTransparency false

universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] [IsAlgClosed k]
  {ω : G → G → G → kˣ} {h : IsAssociatorCocycle ω}
  (X : Center (TwistedGradedVec ω h)) (n : ℕ)

abbrev FullMonomial (k G : Type*) [Field k] [Fintype G] (n : ℕ) :=
  monomial (Word G n) (Root k G)

/-- Removing all powers of the characteristic leaves exactly the same
scalar subgroup. In characteristic zero take exponential characteristic one. -/
theorem prime_to_char (k G : Type*) [Field k] [Fintype G]
    (p m r : ℕ) [ExpChar k p] (e : Fintype.card G = r * p^m) :
    Root k G = rootsOfUnity r k := by
  ext x
  simp only [Root,mem_rootsOfUnity,Units.ext_iff,Units.val_pow_eq_pow_val,
    Units.val_one,e,mul_comm r,ExpChar.pow_prime_pow_mul_eq_one_iff]

theorem word_card (G : Type*) [Fintype G] (n : ℕ) :
    Fintype.card (Word G n) = Fintype.card G ^ (2*n) := by
  simp [Word,pow_mul,sq]

/-- The torsion gauge only depends on the associator. The two kernel tests
are simultaneous, so the endpoint permutation also covers the trivial group. -/
theorem reduction :
    ∃ f : Fin (n-1) → Word G n → Root k G, ∀ b : Script n,
      ends n b = 1 → model f b = 1 → operator X n b = 1 := by
  let := rootableByUnitsOfIsAlgClosed k
  obtain ⟨η,hη,g,t⟩ := h.exists_torsion_representative
  obtain ⟨E,⟨m⟩,_⟩ := equivalent_of_cohomologous h hη g
  let F := FusionCenter.mapEquivalence E.functor
  exact ⟨phase t,fun b he hm => map_kernel F X (braid n b) (kernel t b he hm)⟩

theorem bound :
    ∃ S : Subgroup (Equiv.Perm (Fin n) × FullMonomial k G n),
      ∃ π : S →* (rep X n).range, Function.Surjective π := by
  obtain ⟨f,hf⟩ := reduction X n
  let T := (ends n).prod (model f)
  exact ⟨T.range,range_quotient (braid n) (PresentedGroup.mk_surjective _) T (rep X n)
    fun b e => hf b (congrArg Prod.fst e) (congrArg Prod.snd e)⟩

/-- For nontrivial G the monomial representation already detects endpoints.
This is the quantitative assertion in Theorem 4.2. -/
theorem monomial_bound [Nontrivial G] :
    ∃ S : Subgroup (FullMonomial k G n),
      ∃ π : S →* (rep X n).range, Function.Surjective π := by
  obtain ⟨f,hf⟩ := reduction X n
  exact ⟨(model f).range, range_quotient (braid n) (PresentedGroup.mk_surjective _)
    (model f) (rep X n) fun b e => hf b (ends_eq_one b (run_eq_one f b e)) e⟩

/-- Theorem 4.2, with no restriction on G or the characteristic. -/
theorem propertyF (h : IsAssociatorCocycle ω) :
    PropertyF (Center (TwistedGradedVec ω h)) := by
  intro Y m
  obtain ⟨S,π,hπ⟩ := bound Y m
  exact Finite.of_surjective π hπ

/-- Theorem 4.5. For p-groups the pure braid image is itself a p-group. -/
theorem pure_pGroup {p : ℕ} [Fact p.Prime] (hp : IsPGroup p G) :
    IsPGroup p (pureRep X n).range := by
  apply (pure_iff X n p).mpr
  intro b hb
  obtain ⟨f,hf⟩ := reduction X n
  obtain ⟨a,rfl⟩ := (show Function.Surjective (braid n) from PresentedGroup.mk_surjective _) b
  change ends n a = 1 at hb
  obtain ⟨m,hm⟩ := model_pure_period f hp a hb
  refine ⟨m,?_⟩
  rw [← map_pow]
  exact hf _ (by rw [map_pow,hb,one_pow]) hm

end CatLib.TwistedBraid
