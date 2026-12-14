module

public import Defs
public import Certificates
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace CasarottiPostinghel

/-! ### 1. Monomial Bases for `HomogCubics6` (dim 56) and `HomogSextics3` (dim 28) -/

/-- Exponent `Fin 6 →₀ ℕ` of the `k`-th degree-`3` monomial in `ℂ[u₀, …, u₅]₃`. -/
noncomputable def mon3Finsupp (k : Fin 56) : Fin 6 →₀ ℕ :=
  let (a, b, c) := mon3Triples.getD k.val (0, 0, 0)
  Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1

lemma mon3Finsupp_apply (k : Fin 56) (r : Fin 6) :
    mon3Finsupp k r = tripleCount (mon3Triples.getD k.val (0, 0, 0)) r := by
  unfold mon3Finsupp tripleCount
  rcases mon3Triples.getD k.val (0, 0, 0) with ⟨a, b, c⟩
  simp only [Finsupp.add_apply, Finsupp.single_apply, beq_iff_eq]

lemma mon3Finsupp_degree (k : Fin 56) :
    (mon3Finsupp k).degree = 3 := by
  unfold mon3Finsupp
  rcases mon3Triples.getD k.val (0, 0, 0) with ⟨a, b, c⟩
  simp [map_add, Finsupp.degree_single]

lemma mon3Finsupp_injective : Function.Injective mon3Finsupp := by
  intro j k hjk
  have h1 := List.all_eq_true.mp check_mon3_inj j (List.mem_finRange j)
  have h2 := List.all_eq_true.mp h1 k (List.mem_finRange k)
  have hcond : (List.finRange 6).all (fun r ↦
      tripleCount (mon3Triples.getD j.val (0, 0, 0)) r ==
      tripleCount (mon3Triples.getD k.val (0, 0, 0)) r) = true := by
    rw [List.all_eq_true]
    intro r _
    rw [beq_iff_eq, ← mon3Finsupp_apply, ← mon3Finsupp_apply, hjk]
  simp only [hcond, ↓reduceIte, beq_iff_eq] at h2
  exact h2

lemma mon3Finsupp_surjective (d : Fin 6 →₀ ℕ) (hd : d.degree = 3) :
    ∃ k : Fin 56, mon3Finsupp k = d := by
  have hsum : d 0 + d 1 + d 2 + d 3 + d 4 + d 5 = 3 := by
    rw [← hd, Finsupp.degree_eq_sum]
    simp [Fin.sum_univ_six, add_assoc]
  have h0 : d 0 < 4 := by omega
  have h1 : d 1 < 4 := by omega
  have h2 : d 2 < 4 := by omega
  have h3 : d 3 < 4 := by omega
  have h4 : d 4 < 4 := by omega
  have h5 : d 5 < 4 := by omega
  have hs := check_mon3_surj
  unfold checkMon3Surj at hs
  have s0 := List.all_eq_true.mp hs (d 0) (List.mem_range.mpr h0)
  have s1 := List.all_eq_true.mp s0 (d 1) (List.mem_range.mpr h1)
  have s2 := List.all_eq_true.mp s1 (d 2) (List.mem_range.mpr h2)
  have s3 := List.all_eq_true.mp s2 (d 3) (List.mem_range.mpr h3)
  have s4 := List.all_eq_true.mp s3 (d 4) (List.mem_range.mpr h4)
  have s5 := List.all_eq_true.mp s4 (d 5) (List.mem_range.mpr h5)
  simp only [hsum, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at s5
  rcases s5 with ⟨k, _, hk⟩
  refine ⟨k, ?_⟩
  ext r
  rw [mon3Finsupp_apply]
  have hr := List.all_eq_true.mp hk r (List.mem_finRange r)
  rw [beq_iff_eq] at hr
  rw [hr]
  fin_cases r <;> rfl

/-- Coordinate isomorphism `HomogCubics6 ≃ₗ[ℂ] (Fin 56 → ℂ)` in the monomial basis. -/
noncomputable def toCoordCubics : HomogCubics6 ≃ₗ[ℂ] (Fin 56 → ℂ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun F k ↦ F.1.coeff (mon3Finsupp k)
      map_add' := fun _ _ ↦ by ext k; simp
      map_smul' := fun _ _ ↦ by ext k; simp }
    { toFun := fun c ↦ ⟨∑ k : Fin 56, MvPolynomial.monomial (mon3Finsupp k) (c k), by
        refine Submodule.sum_mem HomogCubics6 fun k _ ↦ ?_
        exact MvPolynomial.isHomogeneous_monomial (c k) (mon3Finsupp_degree k)⟩
      map_add' := fun c1 c2 ↦ by
        ext1; simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext1
        change ∑ k : Fin 56, MvPolynomial.monomial (mon3Finsupp k) (a • c k) =
          a • ∑ k : Fin 56, MvPolynomial.monomial (mon3Finsupp k) (c k)
        simp only [LinearMap.map_smul, Finset.smul_sum] }
    (by
      ext c j
      simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, mon3Finsupp_injective.eq_iff])
    (by
      ext F d
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hd : d.degree = 3
      · rcases mon3Finsupp_surjective d hd with ⟨k, rfl⟩
        simp [mon3Finsupp_injective.eq_iff]
      · have hzero : F.1.coeff d = 0 := by
          by_contra hne
          exact hd (by rw [Finsupp.degree_eq_weight_one]; exact F.2 hne)
        rw [hzero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : mon3Finsupp k ≠ d := fun h ↦ hd (h ▸ mon3Finsupp_degree k)
        simp [hne])

lemma finrank_HomogCubics6 : Module.finrank ℂ HomogCubics6 = 56 := by
  rw [toCoordCubics.finrank_eq, Module.finrank_fin_fun]

/-- Exponent `Fin 3 →₀ ℕ` of the `m`-th degree-`6` monomial in `ℂ[x₀, x₁, x₂]₆`. -/
noncomputable def mon6Finsupp (m : Fin 28) : Fin 3 →₀ ℕ :=
  let (a, b, c) := mon6Exps.getD m.val (0, 0, 0)
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

lemma mon6Finsupp_apply (m : Fin 28) :
    (mon6Finsupp m 0, mon6Finsupp m 1, mon6Finsupp m 2) = mon6Exps.getD m.val (0, 0, 0) := by
  unfold mon6Finsupp
  rcases mon6Exps.getD m.val (0, 0, 0) with ⟨a, b, c⟩
  simp [Finsupp.single_apply]

lemma mon6Finsupp_degree (m : Fin 28) :
    (mon6Finsupp m).degree = 6 := by
  have h1 := List.all_eq_true.mp check_mon6_sum m (List.mem_finRange m)
  unfold mon6Finsupp
  rcases h : mon6Exps.getD m.val (0, 0, 0) with ⟨a, b, c⟩
  rw [h] at h1
  simp only [beq_iff_eq] at h1
  simp [map_add, Finsupp.degree_single, h1]

lemma mon6Finsupp_injective : Function.Injective mon6Finsupp := by
  intro m1 m2 h12
  have h1 := List.all_eq_true.mp check_mon6_inj m1 (List.mem_finRange m1)
  have h2 := List.all_eq_true.mp h1 m2 (List.mem_finRange m2)
  have heq : mon6Exps.getD m1.val (0, 0, 0) = mon6Exps.getD m2.val (0, 0, 0) := by
    rw [← mon6Finsupp_apply, ← mon6Finsupp_apply, h12]
  simp only [heq, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at h2
  exact h2

lemma mon6Finsupp_surjective (d : Fin 3 →₀ ℕ) (hd : d.degree = 6) :
    ∃ m : Fin 28, mon6Finsupp m = d := by
  have hsum : d 0 + d 1 + d 2 = 6 := by
    rw [← hd, Finsupp.degree_eq_sum]
    simp [Fin.sum_univ_three, add_assoc]
  have ha : d 0 < 7 := by omega
  have hb : d 1 < 7 := by omega
  have hc : d 2 < 7 := by omega
  have hs := check_mon6_surj
  unfold checkMon6Surj at hs
  have s0 := List.all_eq_true.mp hs (d 0) (List.mem_range.mpr ha)
  have s1 := List.all_eq_true.mp s0 (d 1) (List.mem_range.mpr hb)
  have s2 := List.all_eq_true.mp s1 (d 2) (List.mem_range.mpr hc)
  simp only [hsum, beq_self_eq_true, ↓reduceIte, List.any_eq_true] at s2
  rcases s2 with ⟨m, _, hm⟩
  rw [beq_iff_eq, ← mon6Finsupp_apply] at hm
  refine ⟨m, ?_⟩
  ext i
  fin_cases i
  · exact congrArg Prod.fst hm
  · exact congrArg (fun x ↦ x.2.1) hm
  · exact congrArg (fun x ↦ x.2.2) hm

/-- Coordinate isomorphism `HomogSextics3 ≃ₗ[ℂ] (Fin 28 → ℂ)` in the monomial basis. -/
noncomputable def toCoordSextics : HomogSextics3 ≃ₗ[ℂ] (Fin 28 → ℂ) :=
  LinearEquiv.ofLinearMap
    { toFun := fun P m ↦ P.1.coeff (mon6Finsupp m)
      map_add' := fun _ _ ↦ by ext m; simp
      map_smul' := fun _ _ ↦ by ext m; simp }
    { toFun := fun c ↦ ⟨∑ m : Fin 28, MvPolynomial.monomial (mon6Finsupp m) (c m), by
        refine Submodule.sum_mem HomogSextics3 fun m _ ↦ ?_
        exact MvPolynomial.isHomogeneous_monomial (c m) (mon6Finsupp_degree m)⟩
      map_add' := fun c1 c2 ↦ by
        ext1; simp [map_add, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        ext1
        change ∑ m : Fin 28, MvPolynomial.monomial (mon6Finsupp m) (a • c m) =
          a • ∑ m : Fin 28, MvPolynomial.monomial (mon6Finsupp m) (c m)
        simp only [LinearMap.map_smul, Finset.smul_sum] }
    (by
      ext c j
      simp [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, mon6Finsupp_injective.eq_iff])
    (by
      ext P d
      simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      by_cases hd : d.degree = 6
      · rcases mon6Finsupp_surjective d hd with ⟨m, rfl⟩
        simp [mon6Finsupp_injective.eq_iff]
      · have hzero : P.1.coeff d = 0 := by
          by_contra hne
          exact hd (by rw [Finsupp.degree_eq_weight_one]; exact P.2 hne)
        rw [hzero]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have hne : mon6Finsupp m ≠ d := fun h ↦ hd (h ▸ mon6Finsupp_degree m)
        simp [hne])

lemma finrank_HomogSextics3 : Module.finrank ℂ HomogSextics3 = 28 := by
  rw [toCoordSextics.finrank_eq, Module.finrank_fin_fun]

/-! ### 2. Dimension of `I(V_{2,2})₃` via Surjective Veronese Pullback -/

/-- Exponent `Fin 3 →₀ ℕ` of the `s`-th degree-`2` ternary monomial (`x₀², x₀x₁, x₀x₂, x₁², x₁x₂, x₂²`). -/
noncomputable def mon2Finsupp (s : Fin 6) : Fin 3 →₀ ℕ :=
  let (a, b, c) := mon2Exp s
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- The `s`-th degree-`2` ternary monomial `x^{mon2Exp s} ∈ ℂ[x₀, x₁, x₂]₂`. -/
noncomputable def mon2Poly (s : Fin 6) : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.monomial (mon2Finsupp s) 1

lemma eval_mon2Poly (a : Fin 3 → ℂ) (s : Fin 6) :
    MvPolynomial.eval a (mon2Poly s) = veronesePt a s := by
  fin_cases s <;>
    simp [mon2Poly, mon2Finsupp, mon2Exp, veronesePt, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype, Fin.prod_univ_three, pow_two]

lemma mon2Poly_isHomogeneous (s : Fin 6) : (mon2Poly s).IsHomogeneous 2 := by
  refine MvPolynomial.isHomogeneous_monomial 1 ?_
  fin_cases s <;> simp [mon2Finsupp, mon2Exp, map_add, Finsupp.degree_single]

lemma aeval_mon2Poly_mon3 (k : Fin 56) :
    MvPolynomial.aeval mon2Poly (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ)) =
      let (a, b, c) := mon3Triples.getD k.val (0, 0, 0)
      MvPolynomial.monomial (mon2Finsupp a + mon2Finsupp b + mon2Finsupp c) 1 := by
  unfold mon3Finsupp
  rcases mon3Triples.getD k.val (0, 0, 0) with ⟨a, b, c⟩
  have hmon : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ) =
      MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul]
  rw [hmon, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
  simp only [mon2Poly, MvPolynomial.monomial_mul, mul_one]

lemma aeval_mon2Poly_mem_sextics (F : HomogCubics6) :
    MvPolynomial.aeval mon2Poly F.1 ∈ HomogSextics3 := by
  have hF := toCoordCubics.symm_apply_apply F
  rw [← hF]
  change MvPolynomial.aeval mon2Poly
      (∑ k : Fin 56, MvPolynomial.monomial (mon3Finsupp k) (toCoordCubics F k)) ∈ HomogSextics3
  rw [map_sum]
  refine Submodule.sum_mem HomogSextics3 fun k _ ↦ ?_
  have hsmul : MvPolynomial.monomial (mon3Finsupp k) (toCoordCubics F k) =
      (toCoordCubics F k) • MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, map_smul]
  refine HomogSextics3.smul_mem _ ?_
  rw [aeval_mon2Poly_mon3]
  rcases mon3Triples.getD k.val (0, 0, 0) with ⟨a, b, c⟩
  refine MvPolynomial.isHomogeneous_monomial 1 ?_
  have hdeg : ∀ s : Fin 6, (mon2Finsupp s).degree = 2 := by
    intro s; fin_cases s <;> simp [mon2Finsupp, mon2Exp, map_add, Finsupp.degree_single]
  simp [map_add, hdeg]

/-- Veronese pullback `ℂ[u₀, …, u₅]₃ →ₗ[ℂ] ℂ[x₀, x₁, x₂]₆` substituting `u_s ↦ mon2Poly s`. -/
noncomputable def veronesePullback : HomogCubics6 →ₗ[ℂ] HomogSextics3 where
  toFun F := ⟨MvPolynomial.aeval mon2Poly F.1, aeval_mon2Poly_mem_sextics F⟩
  map_add' F G := by ext1; simp
  map_smul' c F := by ext1; simp

lemma eval_veronesePullback (a : Fin 3 → ℂ) (F : HomogCubics6) :
    MvPolynomial.eval a (veronesePullback F).1 = MvPolynomial.eval (veronesePt a) F.1 := by
  change MvPolynomial.eval a (MvPolynomial.aeval mon2Poly F.1) = MvPolynomial.eval (veronesePt a) F.1
  induction F.1 using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p s hp => simp [map_mul, hp, eval_mon2Poly]

lemma veronesePullback_surjective : Function.Surjective veronesePullback := by
  intro P
  have hP := toCoordSextics.symm_apply_apply P
  rw [← hP]
  refine ⟨∑ m : Fin 28, (toCoordSextics P m) •
      ⟨MvPolynomial.monomial (mon3Finsupp (mon6Preimage.getD m.val 0)) 1,
        MvPolynomial.isHomogeneous_monomial 1 (mon3Finsupp_degree _)⟩, ?_⟩
  simp only [map_sum, map_smul]
  ext1
  change ∑ m : Fin 28, (toCoordSextics P m) •
      MvPolynomial.aeval mon2Poly
        (MvPolynomial.monomial (mon3Finsupp (mon6Preimage.getD m.val 0)) (1 : ℂ)) =
      ∑ m : Fin 28, MvPolynomial.monomial (mon6Finsupp m) (toCoordSextics P m)
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [aeval_mon2Poly_mon3]
  have hchk := List.all_eq_true.mp check_mon6_preimage m.val (List.mem_range.mpr m.isLt)
  rcases htri : mon3Triples.getD (mon6Preimage.getD m.val 0).val (0, 0, 0) with ⟨a, b, c⟩
  simp only [htri, beq_iff_eq] at hchk
  have hfs : mon2Finsupp a + mon2Finsupp b + mon2Finsupp c = mon6Finsupp m := by
    unfold mon2Finsupp mon6Finsupp
    rcases ha : mon2Exp a with ⟨ea0, ea1, ea2⟩
    rcases hb : mon2Exp b with ⟨eb0, eb1, eb2⟩
    rcases hc : mon2Exp c with ⟨ec0, ec1, ec2⟩
    rcases hm : mon6Exps.getD m.val (0, 0, 0) with ⟨m0, m1, m2⟩
    rw [ha, hb, hc, hm] at hchk
    simp only [Prod.mk.injEq] at hchk
    ext i
    fin_cases i <;> simp [Finsupp.single_apply, hchk]
  dsimp only
  rw [hfs, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

lemma finrank_idealV22Cubics : Module.finrank ℂ idealV22Cubics = 28 := by
  have heq : idealV22Cubics ≃ₗ[ℂ] LinearMap.ker veronesePullback :=
    LinearEquiv.ofLinearMap
      { toFun := fun F ↦ ⟨⟨F.1, F.2.1⟩, by
          rw [LinearMap.mem_ker]
          ext1
          apply MvPolynomial.funext
          intro a
          rw [eval_veronesePullback, F.2.2 a]
          simp⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      { toFun := fun F ↦ ⟨F.1.1, F.1.2, fun a ↦ by
          have hker : (veronesePullback F.1).1 = 0 := congrArg Subtype.val F.2
          rw [← eval_veronesePullback, hker, map_zero]⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (by ext; rfl)
      (by ext; rfl)
  haveI : Module.Finite ℂ HomogCubics6 := Module.Finite.equiv toCoordCubics.symm
  rw [heq.finrank_eq]
  have hrn := LinearMap.finrank_range_add_finrank_ker veronesePullback
  rw [LinearMap.range_eq_top.mpr veronesePullback_surjective, finrank_top,
    finrank_HomogSextics3, finrank_HomogCubics6] at hrn
  omega

/-! ### 3. Universal Defectivity of `ℒ₅(V_{2,2}, 2⁵)` for ALL 5-Tuples -/

/-- The `6` quadratic adjugate polynomials `adj(A)_{ij} ∈ I(V_{2,2})₂`. -/
noncomputable def adjPoly (r : Fin 6) : MvPolynomial (Fin 6) ℂ :=
  match r with
  | ⟨0, _⟩ => MvPolynomial.X 3 * MvPolynomial.X 5 - MvPolynomial.X 4 * MvPolynomial.X 4
  | ⟨1, _⟩ => MvPolynomial.X 2 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 5
  | ⟨2, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 4 - MvPolynomial.X 2 * MvPolynomial.X 3
  | ⟨3, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 5 - MvPolynomial.X 2 * MvPolynomial.X 2
  | ⟨4, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 4
  | ⟨5, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 3 - MvPolynomial.X 1 * MvPolynomial.X 1

lemma adjPoly_isHomogeneous (r : Fin 6) : (adjPoly r).IsHomogeneous 2 := by
  have hXX : ∀ i j : Fin 6, (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 6) ℂ).IsHomogeneous 2 :=
    fun i j ↦ (MvPolynomial.isHomogeneous_X ℂ i).mul (MvPolynomial.isHomogeneous_X ℂ j)
  fin_cases r <;> exact (hXX _ _).sub (hXX _ _)

lemma eval_adjPoly (v : Fin 6 → ℂ) (r : Fin 6) :
    MvPolynomial.eval v (adjPoly r) = vecSym (Matrix.adjugate (symMat v)) r := by
  fin_cases r <;>
    simp [adjPoly, vecSym, symMat, Matrix.adjugate_fin_three] <;> ring

lemma eval_adjPoly_veronese (a : Fin 3 → ℂ) (r : Fin 6) :
    MvPolynomial.eval (veronesePt a) (adjPoly r) = 0 := by
  fin_cases r <;> simp [adjPoly, veronesePt] <;> ring

/-- Distinguishing degree-`2` monomial for each `adjPoly r` (proving linear independence of the 6 quadrics). -/
noncomputable def adjDistMon (r : Fin 6) : Fin 6 →₀ ℕ :=
  match r with
  | ⟨0, _⟩ => Finsupp.single 3 1 + Finsupp.single 5 1
  | ⟨1, _⟩ => Finsupp.single 1 1 + Finsupp.single 5 1
  | ⟨2, _⟩ => Finsupp.single 2 1 + Finsupp.single 3 1
  | ⟨3, _⟩ => Finsupp.single 0 1 + Finsupp.single 5 1
  | ⟨4, _⟩ => Finsupp.single 0 1 + Finsupp.single 4 1
  | ⟨5, _⟩ => Finsupp.single 0 1 + Finsupp.single 3 1

lemma coeff_adjDistMon_adjPoly (r s : Fin 6) :
    (adjPoly s).coeff (adjDistMon r) =
      if s = r then (if r.val = 0 ∨ r.val = 3 ∨ r.val = 5 then 1 else -1) else 0 := by
  have hXmul : ∀ (d : Fin 6 →₀ ℕ) (i j : Fin 6),
      (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial (Fin 6) ℂ).coeff d =
        if Finsupp.single i 1 + Finsupp.single j 1 = d then 1 else 0 := by
    intro d i j
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one,
      MvPolynomial.coeff_monomial]
  have hne : ∀ {i j k l : Fin 6},
      (Finsupp.single i (1 : ℕ) + Finsupp.single j 1 = Finsupp.single k 1 + Finsupp.single l 1) ↔
        ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
    intro i j k l
    constructor
    · intro h
      by_cases hik : i = k
      · subst hik
        exact Or.inl ⟨rfl, (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp (add_left_cancel h)⟩
      · have hi := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) h
        simp only [Finsupp.add_apply, Finsupp.single_apply, ↓reduceIte] at hi
        have hil : i = l := by
          by_contra hil
          have h1 : k ≠ i := fun e ↦ hik e.symm
          have h2 : l ≠ i := fun e ↦ hil e.symm
          simp [h1, h2] at hi
        subst hil
        rw [add_comm (Finsupp.single k (1 : ℕ))] at h
        exact Or.inr ⟨rfl, (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp (add_left_cancel h)⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _
  fin_cases r <;> fin_cases s <;>
    simp [adjDistMon, adjPoly, hXmul, hne]

lemma exists_nonzero_ker_six_to_five (M : Matrix (Fin 5) (Fin 6) ℂ) :
    ∃ v : Fin 6 → ℂ, v ≠ 0 ∧ M.mulVec v = 0 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin M)
  have hdom : Module.finrank ℂ (Fin 6 → ℂ) = 6 := Module.finrank_fin_fun ℂ
  have hrng : Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin M)) ≤ 5 := by
    calc Module.finrank ℂ (LinearMap.range (Matrix.mulVecLin M))
        ≤ Module.finrank ℂ (Fin 5 → ℂ) := Submodule.finrank_le _
      _ = 5 := Module.finrank_fin_fun ℂ
  have hker_pos : 0 < Module.finrank ℂ (LinearMap.ker (Matrix.mulVecLin M)) := by omega
  rcases Module.finrank_pos_iff_exists_ne_zero.mp hker_pos with ⟨⟨v, hv⟩, hne⟩
  exact ⟨v, fun h0 ↦ hne (Subtype.ext h0), by simpa [LinearMap.mem_ker] using hv⟩

/-- For EVERY `5`-tuple `p : Fin 5 → Fin 6 → ℂ`, `ℒ₅(V_{2,2}, 2⁵)(p)` contains a nonzero
reducible cubic `L_α · Q_β`, so `dim ℒ₅(V_{2,2}, 2⁵)(p) ≥ 1`. -/
lemma finrank_linearSystemV22_pos (p : Fin 5 → Fin 6 → ℂ) :
    1 ≤ Module.finrank ℂ (linearSystemV22 p) := by
  rcases exists_nonzero_ker_six_to_five (Matrix.of fun i r ↦ p i r) with ⟨α, hα_ne, hα_zero⟩
  rcases exists_nonzero_ker_six_to_five
      (Matrix.of fun i r ↦ vecSym (Matrix.adjugate (symMat (p i))) r) with ⟨β, hβ_ne, hβ_zero⟩
  let L : MvPolynomial (Fin 6) ℂ := ∑ r : Fin 6, MvPolynomial.C (α r) * MvPolynomial.X r
  let Q : MvPolynomial (Fin 6) ℂ := ∑ r : Fin 6, MvPolynomial.C (β r) * adjPoly r
  let F : MvPolynomial (Fin 6) ℂ := L * Q
  have hL_hom : L.IsHomogeneous 1 :=
    Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1) fun r _ ↦ by
      simpa [MvPolynomial.C_mul'] using
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 1).smul_mem (α r)
          (MvPolynomial.isHomogeneous_X ℂ r)
  have hQ_hom : Q.IsHomogeneous 2 :=
    Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 2) fun r _ ↦ by
      simpa [MvPolynomial.C_mul'] using
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 2).smul_mem (β r) (adjPoly_isHomogeneous r)
  have hF_hom : F ∈ HomogCubics6 := hL_hom.mul hQ_hom
  have hF_ideal : F ∈ idealV22Cubics := by
    refine ⟨hF_hom, fun a ↦ ?_⟩
    have hQa : MvPolynomial.eval (veronesePt a) Q = 0 := by
      simp [Q, map_sum, eval_adjPoly_veronese]
    simp [F, hQa]
  have hL_van : ∀ i : Fin 5, MvPolynomial.eval (p i) L = 0 := by
    intro i
    have hi := congrFun hα_zero i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [L, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simpa [mul_comm] using hi
  have hQ_van : ∀ i : Fin 5, MvPolynomial.eval (p i) Q = 0 := by
    intro i
    have hi := congrFun hβ_zero i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    simp only [Q, map_sum, map_mul, MvPolynomial.eval_C, eval_adjPoly]
    simpa [mul_comm] using hi
  have hF_amb : F ∈ linearSystemAmbient p := by
    refine ⟨hF_hom, fun i ↦ ⟨by simp [F, hL_van i], fun r ↦ ?_⟩⟩
    change MvPolynomial.eval (p i) (MvPolynomial.pderiv r (L * Q)) = 0
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      map_mul, map_mul, hL_van i, hQ_van i]
    ring
  have hF_mem : F ∈ linearSystemV22 p := ⟨hF_ideal, hF_amb⟩
  have hL_ne : L ≠ 0 := by
    have ⟨r, hr⟩ : ∃ r : Fin 6, α r ≠ 0 := by
      by_contra h; push Not at h; exact hα_ne (funext h)
    intro hL0
    have hc := congrArg (fun P : MvPolynomial (Fin 6) ℂ ↦ P.coeff (Finsupp.single r 1)) hL0
    simp only [L, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      MvPolynomial.X, MvPolynomial.coeff_monomial, AddMonoidAlgebra.coeff_zero] at hc
    have hsingle : ∀ s : Fin 6, (Finsupp.single s (1 : ℕ) = Finsupp.single r 1) ↔ s = r := by
      intro s
      constructor
      · intro h
        have := congrArg (fun f ↦ f s) h
        simp [Finsupp.single_apply] at this
        exact this.symm
      · rintro rfl; rfl
    simp [hsingle] at hc
    exact hr hc
  have hQ_ne : Q ≠ 0 := by
    have ⟨r, hr⟩ : ∃ r : Fin 6, β r ≠ 0 := by
      by_contra h; push Not at h; exact hβ_ne (funext h)
    intro hQ0
    have hc := congrArg (fun P : MvPolynomial (Fin 6) ℂ ↦ P.coeff (adjDistMon r)) hQ0
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul,
      coeff_adjDistMon_adjPoly, AddMonoidAlgebra.coeff_zero] at hc
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hc
    split_ifs at hc <;> simp_all
  have hF_ne : F ≠ 0 := mul_ne_zero hL_ne hQ_ne
  haveI : Module.Finite ℂ HomogCubics6 := Module.Finite.equiv toCoordCubics.symm
  let incl : linearSystemV22 p →ₗ[ℂ] HomogCubics6 :=
    { toFun := fun G ↦ ⟨G.1, G.2.1.1⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : HomogCubics6 ↦ z.1) h)
  haveI : Module.Finite ℂ (linearSystemV22 p) := Module.Finite.of_injective incl hinj
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨F, hF_mem⟩, fun h0 ↦ hF_ne (congrArg Subtype.val h0)⟩

/-! ### 4. Explicit Witness `p₀`: Invertibility, `dim ℒ_{5, ν₃(ℙ⁵)} = 26`, and `Sec₅(V_{2,2}³) = ℙ²⁷` -/

/-- The 5 explicit invertible witness points `p₀ : Fin 5 → Fin 6 → ℂ`. -/
def witnessPt (i : Fin 5) (r : Fin 6) : ℂ :=
  ((witnessPtsInt.getD i.val #[]).getD r.val 0 : ℂ)

lemma witnessPt_det_ne_zero (i : Fin 5) : (symMat (witnessPt i)).det ≠ 0 := by
  fin_cases i <;>
    norm_num [witnessPt, witnessPtsInt, symMat, Matrix.det_fin_three]

lemma pderiv_mon3 (v : Fin 6 → ℂ) (k : Fin 56) (r : Fin 6) :
    MvPolynomial.eval v (MvPolynomial.pderiv r (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ))) =
      let (a, b, c) := mon3Triples.getD k.val (0, 0, 0)
      (if a = r then v b * v c else 0) +
      (if b = r then v a * v c else 0) +
      (if c = r then v a * v b else 0) := by
  unfold mon3Finsupp
  rcases mon3Triples.getD k.val (0, 0, 0) with ⟨a, b, c⟩
  have hmon : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ) =
      MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c := by
    simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
  have hX : ∀ x : Fin 6, MvPolynomial.eval v (MvPolynomial.pderiv r (MvPolynomial.X x)) =
      if x = r then 1 else 0 := by
    intro x
    by_cases hxr : x = r
    · subst hxr; simp [MvPolynomial.pderiv_X_self]
    · simp [MvPolynomial.pderiv_X_of_ne (Ne.symm hxr), hxr]
  rw [hmon, Derivation.leibniz, Derivation.leibniz]
  simp only [smul_eq_mul, map_add, map_mul, MvPolynomial.eval_X, hX]
  split_ifs <;> ring

/-- Euler's identity for homogeneous cubics `F ∈ ℂ[u₀, …, u₅]₃`. -/
lemma euler_cubic (F : HomogCubics6) (v : Fin 6 → ℂ) :
    ∑ r : Fin 6, v r * MvPolynomial.eval v (MvPolynomial.pderiv r F.1) = 3 * MvPolynomial.eval v F.1 := by
  have hF := toCoordCubics.symm_apply_apply F
  rw [← hF]
  change ∑ r : Fin 6, v r * MvPolynomial.eval v (MvPolynomial.pderiv r
      (∑ k : Fin 56, MvPolynomial.monomial (mon3Finsupp k) (toCoordCubics F k))) =
      3 * MvPolynomial.eval v
      (∑ k : Fin 56, MvPolynomial.monomial (mon3Finsupp k) (toCoordCubics F k))
  simp only [map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : MvPolynomial.monomial (mon3Finsupp k) (toCoordCubics F k) =
      (toCoordCubics F k) • MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ) := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul]
  have hpderiv_smul : ∀ r : Fin 6, MvPolynomial.pderiv r ((toCoordCubics F k) •
      MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ)) =
      (toCoordCubics F k) • MvPolynomial.pderiv r (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ)) :=
    fun r ↦ (MvPolynomial.pderiv r).map_smul _ _
  simp_rw [hpderiv_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  have hstep : ∑ r : Fin 6, v r * (toCoordCubics F k *
      MvPolynomial.eval v (MvPolynomial.pderiv r (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ)))) =
      toCoordCubics F k * ∑ r : Fin 6, v r *
      MvPolynomial.eval v (MvPolynomial.pderiv r (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hstep]
  have hmon_eval : MvPolynomial.eval v (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ)) =
      let (a, b, c) := mon3Triples.getD k.val (0, 0, 0)
      v a * v b * v c := by
    unfold mon3Finsupp
    rcases mon3Triples.getD k.val (0, 0, 0) with ⟨a, b, c⟩
    have hmon : MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1 + Finsupp.single c 1) (1 : ℂ) =
        MvPolynomial.X a * MvPolynomial.X b * MvPolynomial.X c := by
      simp [MvPolynomial.X, MvPolynomial.monomial_mul_monomial]
    rw [hmon]
    simp
  have hsum_mon : ∑ r : Fin 6, v r *
      MvPolynomial.eval v (MvPolynomial.pderiv r (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ))) =
      3 * MvPolynomial.eval v (MvPolynomial.monomial (mon3Finsupp k) (1 : ℂ)) := by
    rw [hmon_eval]
    simp_rw [pderiv_mon3]
    rcases mon3Triples.getD k.val (0, 0, 0) with ⟨a, b, c⟩
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  rw [hsum_mon]
  ring

/-- Partial-derivative evaluation map `HomogCubics6 →ₗ[ℂ] (Fin 30 → ℂ)` at `witnessPt`. -/
noncomputable def evalDerivMap : HomogCubics6 →ₗ[ℂ] (Fin 30 → ℂ) where
  toFun F row :=
    let i : Fin 5 := ⟨row.val / 6, Nat.div_lt_of_lt_mul row.isLt⟩
    let r : Fin 6 := ⟨row.val % 6, Nat.mod_lt _ (by decide)⟩
    MvPolynomial.eval (witnessPt i) (MvPolynomial.pderiv r F.1)
  map_add' F G := by ext row; simp [map_add]
  map_smul' c F := by ext row; simp [map_smul]

lemma finrank_linearSystemAmbient_witnessPt :
    Module.finrank ℂ (linearSystemAmbient witnessPt) = 26 := by
  have heq : linearSystemAmbient witnessPt ≃ₗ[ℂ] LinearMap.ker evalDerivMap :=
    LinearEquiv.ofLinearMap
      { toFun := fun F ↦ ⟨⟨F.1, F.2.1⟩, by
          rw [LinearMap.mem_ker]
          ext row
          exact (F.2.2 ⟨row.val / 6, Nat.div_lt_of_lt_mul row.isLt⟩).2
            ⟨row.val % 6, Nat.mod_lt _ (by decide)⟩⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      { toFun := fun F ↦ ⟨F.1.1, F.1.2, fun i ↦ by
          have hpd : ∀ r : Fin 6, MvPolynomial.eval (witnessPt i) (MvPolynomial.pderiv r F.1.1) = 0 := by
            intro r
            have hrow : 6 * i.val + r.val < 30 := by omega
            have hk := congrFun F.2 ⟨6 * i.val + r.val, hrow⟩
            have hdiv : (6 * i.val + r.val) / 6 = i.val := by omega
            have hmod : (6 * i.val + r.val) % 6 = r.val := by omega
            simpa [evalDerivMap, hdiv, hmod] using hk
          refine ⟨?_, hpd⟩
          have he := euler_cubic F.1 (witnessPt i)
          simp only [hpd, mul_zero, Finset.sum_const_zero] at he
          have h3 : (3 : ℂ) ≠ 0 := by norm_num
          exact (mul_eq_zero.mp he.symm).resolve_left h3⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (by ext; rfl)
      (by ext; rfl)
  rw [heq.finrank_eq]
  let A1 : Matrix (Fin 30) (Fin 30) ℤ :=
    Matrix.of fun row col ↦ (matA1.getD row.val #[]).getD col.val 0
  let B1 : Matrix (Fin 30) (Fin 30) (ZMod 5) :=
    Matrix.of fun row col ↦ ((matB1Mod5.getD row.val #[]).getD col.val 0 : ZMod 5)
  have hAB : A1.map (Int.cast : ℤ → ZMod 5) * B1 = 1 :=
    checkMatMulMod_spec (p := 5) matA1 matB1Mod5 check_A1_B1_mod5
  have hdet : (A1.map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
    det_map_complex_ne_zero_of_mod_inv (p := 5) (by decide) A1 B1 hAB
  have hsurj : Function.Surjective evalDerivMap := by
    intro y
    let x : Fin 30 → ℂ := (A1.map (Int.cast : ℤ → ℂ))⁻¹.mulVec y
    refine ⟨∑ col : Fin 30, x col •
        ⟨MvPolynomial.monomial (mon3Finsupp (pivCols30.getD col.val 0)) 1,
          MvPolynomial.isHomogeneous_monomial 1 (mon3Finsupp_degree _)⟩, ?_⟩
    rw [map_sum]
    ext row
    simp only [LinearMap.map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hentry : ∀ col : Fin 30,
        evalDerivMap ⟨MvPolynomial.monomial (mon3Finsupp (pivCols30.getD col.val 0)) 1,
          MvPolynomial.isHomogeneous_monomial 1 (mon3Finsupp_degree _)⟩ row =
        (A1.map (Int.cast : ℤ → ℂ)) row col := by
      intro col
      have hchk1 := List.all_eq_true.mp check_matA1_entries row.val (List.mem_range.mpr row.isLt)
      have hchk2 := List.all_eq_true.mp hchk1 col.val (List.mem_range.mpr col.isLt)
      rw [beq_iff_eq] at hchk2
      change MvPolynomial.eval (witnessPt ⟨row.val / 6, _⟩)
          (MvPolynomial.pderiv ⟨row.val % 6, _⟩
            (MvPolynomial.monomial (mon3Finsupp (pivCols30.getD col.val 0)) 1)) =
          (((matA1.getD row.val #[]).getD col.val 0 : ℤ) : ℂ)
      rw [pderiv_mon3, hchk2]
      unfold pderivEntryInt witnessPt
      dsimp only
      rcases mon3Triples.getD (pivCols30.getD col.val 0).val (0, 0, 0) with ⟨a, b, c⟩
      by_cases ha : a.val = row.val % 6 <;>
        by_cases hb : b.val = row.val % 6 <;>
        by_cases hc : c.val = row.val % 6 <;>
        simp [Fin.ext_iff, ha, hb, hc, Int.cast_add, Int.cast_mul, Int.cast_zero]
    simp_rw [hentry]
    have hmul : ∑ col : Fin 30, x col * (A1.map (Int.cast : ℤ → ℂ)) row col =
        ((A1.map (Int.cast : ℤ → ℂ)).mulVec x) row := by
      simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    change ((A1.map (Int.cast : ℤ → ℂ)).mulVec ((A1.map (Int.cast : ℤ → ℂ))⁻¹.mulVec y)) row = y row
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  haveI : Module.Finite ℂ HomogCubics6 := Module.Finite.equiv toCoordCubics.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker evalDerivMap
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    finrank_HomogCubics6] at hrn
  omega

lemma quadric_eq_sum (v : Fin 6 → ℂ) :
    quadric v = ∑ s : Fin 6, MvPolynomial.C ((qScale s : ℂ) * v s) * mon2Poly s := by
  have hm : ∀ s : Fin 6, mon2Poly s =
      match s with
      | ⟨0, _⟩ => MvPolynomial.X 0 ^ 2
      | ⟨1, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 1
      | ⟨2, _⟩ => MvPolynomial.X 0 * MvPolynomial.X 2
      | ⟨3, _⟩ => MvPolynomial.X 1 ^ 2
      | ⟨4, _⟩ => MvPolynomial.X 1 * MvPolynomial.X 2
      | ⟨5, _⟩ => MvPolynomial.X 2 ^ 2 := by
    intro s; fin_cases s <;>
      simp [mon2Poly, mon2Finsupp, mon2Exp, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype, Fin.prod_univ_three]
  unfold quadric
  rw [Fin.sum_univ_six]
  simp only [hm, qScale, Int.cast_one, Int.cast_ofNat, one_mul, map_mul]
  ring

lemma quadric_isHomogeneous (v : Fin 6 → ℂ) : (quadric v).IsHomogeneous 2 := by
  rw [quadric_eq_sum]
  refine Submodule.sum_mem (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 2) fun s _ ↦ ?_
  rw [← MvPolynomial.smul_eq_C_mul]
  exact (MvPolynomial.homogeneousSubmodule (Fin 3) ℂ 2).smul_mem _ (mon2Poly_isHomogeneous s)

/-- Basis vector in `ℂ⁶` whose associated quadric equals `mon2Poly t`. -/
noncomputable def basisQuadVec (t : Fin 6) : Fin 6 → ℂ :=
  fun s ↦ if s = t then (qScale t : ℂ)⁻¹ else 0

lemma quadric_basisQuadVec (t : Fin 6) : quadric (basisQuadVec t) = mon2Poly t := by
  rw [quadric_eq_sum]
  have hne : (qScale t : ℂ) ≠ 0 := by fin_cases t <;> norm_num [qScale]
  simp only [basisQuadVec, mul_ite, mul_zero, apply_ite MvPolynomial.C, map_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_inv_cancel₀ hne, map_one, one_mul]

lemma coeff_terracini_gen (m k : Fin 28) :
    let i : Fin 5 := ⟨k.val / 6, by omega⟩
    let t : Fin 6 := ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩
    (quadric (witnessPt i) ^ 2 * mon2Poly t).coeff (mon6Finsupp m) =
      ((terraciniEntryInt m.val k.val : ℤ) : ℂ) := by
  intro i t
  rw [pow_two, quadric_eq_sum]
  simp only [Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ s1 s2 : Fin 6,
      (MvPolynomial.C ((qScale s1 : ℂ) * witnessPt i s1) * mon2Poly s1 *
          (MvPolynomial.C ((qScale s2 : ℂ) * witnessPt i s2) * mon2Poly s2) * mon2Poly t).coeff
        (mon6Finsupp m) =
      if (let (e10, e11, e12) := mon2Exp s1
          let (e20, e21, e22) := mon2Exp s2
          let (et0, et1, et2) := mon2Exp t
          (e10 + e20 + et0, e11 + e21 + et1, e12 + e22 + et2) == mon6Exps.getD m.val (0, 0, 0))
      then ((qScale s1 * (witnessPtsInt.getD i.val #[]).getD s1.val 0) *
            (qScale s2 * (witnessPtsInt.getD i.val #[]).getD s2.val 0) : ℤ)
      else 0 := by
    intro s1 s2
    have hmul :
        MvPolynomial.C ((qScale s1 : ℂ) * witnessPt i s1) * mon2Poly s1 *
          (MvPolynomial.C ((qScale s2 : ℂ) * witnessPt i s2) * mon2Poly s2) * mon2Poly t =
        MvPolynomial.monomial (mon2Finsupp s1 + mon2Finsupp s2 + mon2Finsupp t)
          (((qScale s1 : ℂ) * witnessPt i s1) * ((qScale s2 : ℂ) * witnessPt i s2)) := by
      simp only [mon2Poly, MvPolynomial.C_mul_monomial, MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hmul, MvPolynomial.coeff_monomial]
    have hiff : mon2Finsupp s1 + mon2Finsupp s2 + mon2Finsupp t = mon6Finsupp m ↔
        ((let (e10, e11, e12) := mon2Exp s1
          let (e20, e21, e22) := mon2Exp s2
          let (et0, et1, et2) := mon2Exp t
          (e10 + e20 + et0, e11 + e21 + et1, e12 + e22 + et2) == mon6Exps.getD m.val (0, 0, 0)) = true) := by
      unfold mon2Finsupp mon6Finsupp
      rcases mon2Exp s1 with ⟨e10, e11, e12⟩
      rcases mon2Exp s2 with ⟨e20, e21, e22⟩
      rcases mon2Exp t with ⟨et0, et1, et2⟩
      rcases mon6Exps.getD m.val (0, 0, 0) with ⟨m0, m1, m2⟩
      simp only [beq_iff_eq, Prod.mk.injEq, Finsupp.ext_iff]
      constructor
      · intro h
        refine ⟨?_, ?_, ?_⟩
        · simpa [Finsupp.single_apply] using h 0
        · simpa [Finsupp.single_apply] using h 1
        · simpa [Finsupp.single_apply] using h 2
      · rintro ⟨h0, h1, h2⟩ r
        fin_cases r <;> simp [h0, h1, h2]
    by_cases h : mon2Finsupp s1 + mon2Finsupp s2 + mon2Finsupp t = mon6Finsupp m
    · simp only [h, hiff.mp h, ↓reduceIte]
      unfold witnessPt
      push_cast
      rfl
    · have hfalse : (let (e10, e11, e12) := mon2Exp s1
          let (e20, e21, e22) := mon2Exp s2
          let (et0, et1, et2) := mon2Exp t
          (e10 + e20 + et0, e11 + e21 + et1, e12 + e22 + et2) == mon6Exps.getD m.val (0, 0, 0)) = false :=
        Bool.eq_false_iff.mpr (mt hiff.mpr h)
      simp only [h, hfalse, Bool.false_eq_true, ↓reduceIte]
  simp_rw [hterm]
  have hfold2 : ∀ s1 : Fin 6, ∀ acc1 : ℤ,
      (List.finRange 6).foldl (fun acc2 s2 ↦
        if ((mon2Exp s1).1 + (mon2Exp s2).1 + (mon2Exp t).1,
            (mon2Exp s1).2.1 + (mon2Exp s2).2.1 + (mon2Exp t).2.1,
            (mon2Exp s1).2.2 + (mon2Exp s2).2.2 + (mon2Exp t).2.2) == mon6Exps.getD m.val (0, 0, 0)
        then acc2 + qScale s1 * (witnessPtsInt.getD i.val #[]).getD s1.val 0 *
            (qScale s2 * (witnessPtsInt.getD i.val #[]).getD s2.val 0)
        else acc2) acc1 =
      acc1 + ∑ s2 : Fin 6,
        if ((mon2Exp s1).1 + (mon2Exp s2).1 + (mon2Exp t).1,
            (mon2Exp s1).2.1 + (mon2Exp s2).2.1 + (mon2Exp t).2.1,
            (mon2Exp s1).2.2 + (mon2Exp s2).2.2 + (mon2Exp t).2.2) == mon6Exps.getD m.val (0, 0, 0)
        then qScale s1 * (witnessPtsInt.getD i.val #[]).getD s1.val 0 *
            (qScale s2 * (witnessPtsInt.getD i.val #[]).getD s2.val 0)
        else 0 := fun s1 acc1 ↦ foldl_finRange_cond_eq_sum _ _ acc1
  have hfold : terraciniEntryInt m.val k.val =
      ∑ s1 : Fin 6, ∑ s2 : Fin 6,
        if ((mon2Exp s1).1 + (mon2Exp s2).1 + (mon2Exp t).1,
            (mon2Exp s1).2.1 + (mon2Exp s2).2.1 + (mon2Exp t).2.1,
            (mon2Exp s1).2.2 + (mon2Exp s2).2.2 + (mon2Exp t).2.2) == mon6Exps.getD m.val (0, 0, 0)
        then qScale s1 * (witnessPtsInt.getD i.val #[]).getD s1.val 0 *
            (qScale s2 * (witnessPtsInt.getD i.val #[]).getD s2.val 0)
        else 0 := by
    change (List.finRange 6).foldl (fun acc1 s1 ↦
        (List.finRange 6).foldl (fun acc2 s2 ↦
          if ((mon2Exp s1).1 + (mon2Exp s2).1 + (mon2Exp t).1,
              (mon2Exp s1).2.1 + (mon2Exp s2).2.1 + (mon2Exp t).2.1,
              (mon2Exp s1).2.2 + (mon2Exp s2).2.2 + (mon2Exp t).2.2) == mon6Exps.getD m.val (0, 0, 0)
          then acc2 + qScale s1 * (witnessPtsInt.getD i.val #[]).getD s1.val 0 *
              (qScale s2 * (witnessPtsInt.getD i.val #[]).getD s2.val 0)
          else acc2) acc1) 0 = _
    simp_rw [hfold2]
    rw [foldl_finRange_add_eq_sum, zero_add]
  rw [hfold]
  simp only [Int.cast_sum, Int.cast_ite, Int.cast_zero]
  exact Finset.sum_comm

lemma terraciniSecant5_witnessPt : terraciniSecant5 witnessPt = HomogSextics3 := by
  apply le_antisymm
  · rw [terraciniSecant5, Submodule.span_le]
    rintro P ⟨i, w, rfl⟩
    exact ((quadric_isHomogeneous (witnessPt i)).pow 2).mul (quadric_isHomogeneous w)
  · let A2 : Matrix (Fin 28) (Fin 28) ℤ :=
      Matrix.of fun m k ↦ (matA2.getD m.val #[]).getD k.val 0
    let B2 : Matrix (Fin 28) (Fin 28) (ZMod 5) :=
      Matrix.of fun m k ↦ ((matB2Mod5.getD m.val #[]).getD k.val 0 : ZMod 5)
    have hAB : A2.map (Int.cast : ℤ → ZMod 5) * B2 = 1 :=
      checkMatMulMod_spec (p := 5) matA2 matB2Mod5 check_A2_B2_mod5
    have hdet : (A2.map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
      det_map_complex_ne_zero_of_mod_inv (p := 5) (by decide) A2 B2 hAB
    intro P hP
    let y : Fin 28 → ℂ := toCoordSextics ⟨P, hP⟩
    let c : Fin 28 → ℂ := (A2.map (Int.cast : ℤ → ℂ))⁻¹.mulVec y
    have hgen_mem : ∀ k : Fin 28,
        quadric (witnessPt ⟨k.val / 6, by omega⟩) ^ 2 *
          mon2Poly ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩ ∈ terraciniSecant5 witnessPt := by
      intro k
      rw [← quadric_basisQuadVec ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩]
      exact Submodule.subset_span ⟨⟨k.val / 6, by omega⟩, basisQuadVec _, rfl⟩
    have hsum_mem : ∑ k : Fin 28, c k •
        (quadric (witnessPt ⟨k.val / 6, by omega⟩) ^ 2 *
          mon2Poly ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) ∈ terraciniSecant5 witnessPt :=
      Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hgen_mem k)
    have hsum_eq : ∑ k : Fin 28, c k •
        (quadric (witnessPt ⟨k.val / 6, by omega⟩) ^ 2 *
          mon2Poly ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) = P := by
      have hhom : ∑ k : Fin 28, c k •
          (quadric (witnessPt ⟨k.val / 6, by omega⟩) ^ 2 *
            mon2Poly ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩) ∈ HomogSextics3 :=
        Submodule.sum_mem HomogSextics3 fun k _ ↦
          HomogSextics3.smul_mem _
            (((quadric_isHomogeneous _).pow 2).mul (mon2Poly_isHomogeneous _))
      suffices hcoord : toCoordSextics ⟨_, hhom⟩ = y by
        have := congrArg Subtype.val (toCoordSextics.injective hcoord)
        exact this
      ext m
      change (∑ k : Fin 28, c k •
          (quadric (witnessPt ⟨k.val / 6, by omega⟩) ^ 2 *
            mon2Poly ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩)).coeff (mon6Finsupp m) = y m
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, coeff_terracini_gen]
      have hentry : ∀ k : Fin 28,
          ((terraciniEntryInt m.val k.val : ℤ) : ℂ) = (A2.map (Int.cast : ℤ → ℂ)) m k := by
        intro k
        have h1 := List.all_eq_true.mp check_matA2_entries m.val (List.mem_range.mpr m.isLt)
        have h2 := List.all_eq_true.mp h1 k.val (List.mem_range.mpr k.isLt)
        rw [beq_iff_eq] at h2
        change ((terraciniEntryInt m.val k.val : ℤ) : ℂ) = (((matA2.getD m.val #[]).getD k.val 0 : ℤ) : ℂ)
        rw [h2]
      simp_rw [hentry]
      have hmul : ∑ k : Fin 28, c k * (A2.map (Int.cast : ℤ → ℂ)) m k =
          ((A2.map (Int.cast : ℤ → ℂ)).mulVec c) m := by
        simp [Matrix.mulVec, dotProduct, mul_comm]
      rw [hmul]
      change ((A2.map (Int.cast : ℤ → ℂ)).mulVec ((A2.map (Int.cast : ℤ → ℂ))⁻¹.mulVec y)) m = y m
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.one_mulVec]
    rw [← hsum_eq]
    exact hsum_mem

/-! ### 5. Complete Conics Determinantal Obstruction -/

lemma det_sum_five_completeConic_eq_zero (c : Fin 5 → ℂ) (q : Fin 5 → Fin 6 → ℂ) :
    (∑ i : Fin 5, c i • completeConicMap (q i)).det = 0 := by
  let V : Matrix (Fin 5) (Fin 6) ℂ :=
    Matrix.of fun i j ↦ vecSym (Matrix.adjugate (symMat (q i))) j
  rcases exists_nonzero_ker_six_to_five V with ⟨w, hw_ne, hw_zero⟩
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨w, hw_ne, ?_⟩
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    completeConicMap, Matrix.vecMulVec_apply, Pi.zero_apply]
  calc ∑ b : Fin 6, (∑ i : Fin 5, c i * (q i a * vecSym (Matrix.adjugate (symMat (q i))) b)) * w b
      = ∑ i : Fin 5, c i * q i a *
          ∑ b : Fin 6, vecSym (Matrix.adjugate (symMat (q i))) b * w b := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hi := congrFun hw_zero i
        simp only [V, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
        rw [hi, mul_zero]

lemma exists_completeConic_sum_det_ne_zero :
    ∃ (m : ℕ) (c : Fin m → ℂ) (q : Fin m → Fin 6 → ℂ),
      (∑ i : Fin m, c i • completeConicMap (q i)).det ≠ 0 := by
  let q : Fin 6 → Fin 6 → ℂ := fun r a ↦ ((conicPtsInt.getD r.val #[]).getD a.val 0 : ℂ)
  refine ⟨6, fun _ ↦ 1, q, ?_⟩
  let S : Matrix (Fin 6) (Fin 6) ℤ :=
    Matrix.of fun a b ↦ (matS.getD a.val #[]).getD b.val 0
  let SInv : Matrix (Fin 6) (Fin 6) (ZMod 3) :=
    Matrix.of fun a b ↦ ((matSInvMod3.getD a.val #[]).getD b.val 0 : ZMod 3)
  have hAB : S.map (Int.cast : ℤ → ZMod 3) * SInv = 1 :=
    checkMatMulMod_spec (p := 3) matS matSInvMod3 check_S_SInv_mod3
  have hdet : (S.map (Int.cast : ℤ → ℂ)).det ≠ 0 :=
    det_map_complex_ne_zero_of_mod_inv (p := 3) (by decide) S SInv hAB
  have heq : (∑ r : Fin 6, (1 : ℂ) • completeConicMap (q r)) = S.map (Int.cast : ℤ → ℂ) := by
    ext a b
    have h1 := List.all_eq_true.mp check_matS_entries a.val (List.mem_range.mpr a.isLt)
    have h2 := List.all_eq_true.mp h1 b.val (List.mem_range.mpr b.isLt)
    rw [beq_iff_eq] at h2
    simp only [one_smul, Matrix.sum_apply, completeConicMap, Matrix.vecMulVec_apply,
      Matrix.map_apply, S, Matrix.of_apply, h2]
    unfold conicSumEntryInt
    rw [foldl_add_eq_sum (fun r ↦ (conicPtsInt.getD r #[]).getD a.val 0 *
        adjEntryInt (conicPtsInt.getD r #[]) b.val) 0, zero_add]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    fin_cases b <;>
      simp [adjEntryInt, vecSym, symMat, Matrix.adjugate_fin_three, q] <;> ring
  rw [heq]
  exact hdet

/-! ### 6. Main Theorem -/

/-- Counterexample to Propositions `2.15` (`\label{E,F}`) and `2.16`
(`\label{identifiability tool proposition}`) of Casarotti–Postinghel
(*Proc. Lond. Math. Soc.* (3) 128 (2024), `arXiv:2301.05276`) at `(n, d, k, h) = (2, 2, 3, 5)`. -/
theorem counterexample_transfer_propositions :
    Module.finrank ℂ HomogCubics6 = 56 ∧
    Module.finrank ℂ HomogSextics3 = 28 ∧
    Module.finrank ℂ idealV22Cubics = 28 ∧
    (∀ p : Fin 5 → Fin 6 → ℂ, 1 ≤ Module.finrank ℂ (linearSystemV22 p)) ∧
    (∃ p : Fin 5 → Fin 6 → ℂ,
      (∀ i : Fin 5, (symMat (p i)).det ≠ 0) ∧
      Module.finrank ℂ (linearSystemAmbient p) = 26 ∧
      terraciniSecant5 p = HomogSextics3) ∧
    (∀ (c : Fin 5 → ℂ) (q : Fin 5 → Fin 6 → ℂ),
      (∑ i : Fin 5, c i • completeConicMap (q i)).det = 0) ∧
    (∃ (m : ℕ) (c : Fin m → ℂ) (q : Fin m → Fin 6 → ℂ),
      (∑ i : Fin m, c i • completeConicMap (q i)).det ≠ 0) :=
  ⟨finrank_HomogCubics6,
   finrank_HomogSextics3,
   finrank_idealV22Cubics,
   finrank_linearSystemV22_pos,
   ⟨witnessPt, witnessPt_det_ne_zero, finrank_linearSystemAmbient_witnessPt,
    terraciniSecant5_witnessPt⟩,
   det_sum_five_completeConic_eq_zero,
   exists_completeConic_sum_det_ne_zero⟩

end CasarottiPostinghel

end
