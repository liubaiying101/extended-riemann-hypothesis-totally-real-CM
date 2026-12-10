module

public import Lib.ClassField.Places.Ideles
public import Lib.HilbertGalois.Quaternion.IndefTraceMatchCentralizer
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorLocalTorus
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPureTensor
public import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorRestricted
import Lib.HilbertGalois.Quaternion.IndefTraceMatchSpan
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorPlaces
import Lib.HilbertGalois.Quaternion.QuadBaseChangeTraceFactorUnramMax
import Lib.HilbertGalois.Quaternion.QuadTwistedNormClass
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Base adelic torus package (`adelicCent`, `adelicCentMax`, finiteness)
-/

@[expose] public section
noncomputable section

open Complex NumberField IsDedekindDomain IsDedekindDomain.FiniteAdeleRing
  IsDedekindDomain.HeightOneSpectrum Lib.HilbertModularForms TauCeti.GlobalNumberFields Polynomial
open scoped Classical Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois

section BaseDefs
variable {F : Type} [Field F] [NumberField F]

/-- Global adelic centralizer `T_A = Subgroup.centralizer {diagEmb δ} ≤ GL₂(𝔸_F^f)`. -/
def adelicCent (δ : GL (Fin 2) F) : Subgroup (GL (Fin 2) (New.𝔸f F)) :=
  Subgroup.centralizer {diagEmb δ}

lemma mem_adelicCent_iff (δ : GL (Fin 2) F) (t : GL (Fin 2) (New.𝔸f F)) :
    t ∈ adelicCent δ ↔ ∀ v, evalGL v t ∈ Subgroup.centralizer {evalGL v (diagEmb δ)} := by
  simp only [adelicCent, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  exact ⟨fun h v ↦ by rw [← map_mul, ← map_mul, h], fun h ↦ gl2_adele_ext fun v ↦ by rw [map_mul, map_mul]; exact h v⟩

/-- Maximal compact subgroup `M_A ≤ adelicCent δ` cut out by `maxCompactSubgroup` at each place. -/
def adelicCentMax (δ : GL (Fin 2) F) : Subgroup (GL (Fin 2) (New.𝔸f F)) where
  carrier := {t | t ∈ adelicCent δ ∧ ∀ v : New.FinPlace F, evalGL v t ∈ maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)})}
  one_mem' := ⟨(adelicCent δ).one_mem, fun v ↦ by rw [map_one]; exact Subgroup.one_mem _⟩
  mul_mem' {a b} ha hb := ⟨(adelicCent δ).mul_mem ha.1 hb.1, fun v ↦ by rw [map_mul]; exact Subgroup.mul_mem _ (ha.2 v) (hb.2 v)⟩
  inv_mem' {a} ha := ⟨(adelicCent δ).inv_mem ha.1, fun v ↦ by rw [map_inv]; exact Subgroup.inv_mem _ (ha.2 v)⟩

lemma mem_adelicCentMax_iff (δ : GL (Fin 2) F) (t : GL (Fin 2) (New.𝔸f F)) :
    t ∈ adelicCentMax δ ↔ ∀ v : New.FinPlace F, evalGL v t ∈ maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}) :=
  ⟨fun h ↦ h.2, fun h ↦ ⟨(mem_adelicCent_iff δ t).mpr fun v ↦
    (iSup_le fun _ ↦ iSup_le fun hU ↦ iSup_le fun _ ↦ hU : maxCompactSubgroup (Subgroup.centralizer {evalGL v (diagEmb δ)}) ≤ _) (h v), h⟩⟩

/-- For any subgroup `K` cut out by compact `K_loc v`, `T_A ⊓ K^q ≤ M_A`. -/
theorem adelicCent_inf_conj_le_max (δ : GL (Fin 2) F) {K : Subgroup (GL (Fin 2) (New.𝔸f F))}
    (K_loc : ∀ v : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField v))) (hK : ∀ g, g ∈ K ↔ ∀ v, evalGL v g ∈ K_loc v)
    (hKcpt : ∀ v, IsCompact (K_loc v : Set (GL (Fin 2) (New.LocField v)))) (q : GL (Fin 2) (New.𝔸f F)) :
    adelicCent δ ⊓ K.map (MulAut.conj q).toMonoidHom ≤ adelicCentMax δ := fun t ⟨htT, htK⟩ ↦
  ⟨htT, fun v ↦ inf_conj_le_maxCompactSubgroup v (evalGL v (diagEmb δ)) (hKcpt v) (evalGL v q)
    ⟨(mem_adelicCent_iff δ t).mp htT v, (restrictedFactor_mem_map_conj_iff _ _ _).mpr
      (by simpa only [map_mul, map_inv] using (hK _).mp ((restrictedFactor_mem_map_conj_iff K q t).mp htK) v)⟩⟩

private lemma inf_K1_conj_le_max (δ : GL (Fin 2) F) (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f F)) :
    adelicCent δ ⊓ (K1 𝔫).map (MulAut.conj q).toMonoidHom ≤ adelicCentMax δ :=
  adelicCent_inf_conj_le_max δ (localK1 𝔫) (mem_K1_iff_forall_evalAt_factor 𝔫) (isCompact_localK1_factor 𝔫) q

private lemma adeleEval_algebraMap (v : New.FinPlace F) (x : F) :
    adeleEvalRingHom v (algebraMap F (New.𝔸f F) x) = algebraMap F (New.LocField v) x :=
  FiniteAdeleRing.algebraMap_apply (𝓞 F) F x v

private lemma eventually_evalGL_mem_localIntGL (g : GL (Fin 2) (New.𝔸f F)) :
    ∀ᶠ v : New.FinPlace F in Filter.cofinite, evalGL v g ∈ New.localIntGL (Fin 2) v := by
  have hint (h : GL (Fin 2) (New.𝔸f F)) : ∀ᶠ v : New.FinPlace F in Filter.cofinite, ∀ i j, (evalGL v h).1 i j ∈ New.LocInt v :=
    Filter.eventually_all.mpr fun i ↦ Filter.eventually_all.mpr fun j ↦ by
      filter_upwards [(h.1 i j).2] with v hv; exact (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 F) F v).mpr hv
  filter_upwards [(hint g).and (hint g⁻¹)] with v ⟨h1, h2⟩
  exact New.mem_intGL.mpr ⟨h1, fun i j ↦ by simpa [map_inv] using h2 i j⟩

private lemma diagEmb_injective : Function.Injective (diagEmb (F := F)) := fun x y h ↦
  Units.ext (Matrix.ext fun i j ↦ algebraMap_finAdele_injective (F := F) (by
    simpa [diagEmb] using congrFun (congrFun (congrArg (fun u : GL (Fin 2) (New.𝔸f F) ↦ u.1) h) i) j))

private lemma elemCentralizer_le_adelicCent (δ : GL (Fin 2) F) :
    (elemCentralizer δ).map diagEmb ≤ adelicCent δ := by
  rintro _ ⟨t, ht, rfl⟩
  simp only [adelicCent, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  rw [← map_mul, ← map_mul, (ht : t * δ = δ * t)]

private lemma finite_quot_of_le {G : Type*} [Group G] {A B : Subgroup G} (hAB : A ≤ B) [Finite (G ⧸ B)] [Finite (↥B ⧸ A.subgroupOf B)] : Finite (G ⧸ A) := by
  let π : (G ⧸ A) → (G ⧸ B) := Quotient.map' id fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr (hAB (QuotientGroup.leftRel_apply.mp h))
  let f : (G ⧸ A) → (G ⧸ B) × (↥B ⧸ A.subgroupOf B) := fun x ↦
    (π x, QuotientGroup.mk ⟨_, QuotientGroup.eq.mp ((QuotientGroup.out_eq' (π x)).trans (congrArg π (QuotientGroup.out_eq' x)).symm)⟩)
  refine Finite.of_injective f fun x y h ↦ ?_; have hq : π x = π y := congrArg Prod.fst h
  have ha := Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp (congrArg Prod.snd h))
  simp only [Subgroup.coe_mul, Subgroup.coe_inv] at ha; rw [hq] at ha; simp only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at ha
  rw [← QuotientGroup.out_eq' x, ← QuotientGroup.out_eq' y, QuotientGroup.eq]; exact ha
end BaseDefs

section EllipticTorus
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Global and local regularity `tr(δ)² ≠ 4 det(δ)` for totally imaginary elliptic `δ`. -/
lemma reg_of_isTotallyImaginaryElliptic {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) :
    δ.1.trace ^ 2 ≠ 4 * (δ.det : F) ∧
      ∀ v : New.FinPlace F, (evalGL v (diagEmb δ)).1.trace ^ 2 ≠ 4 * ((evalGL v (diagEmb δ)).det : New.LocField v) := by
  have hglobal : δ.1.trace ^ 2 ≠ 4 * (δ.det : F) := by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    intro heq; have h1 := congrArg (realEmb τ) heq; rw [map_pow, map_mul, map_ofNat] at h1; linarith [hδ τ]
  refine ⟨hglobal, fun v heq ↦ hglobal ((algebraMap F (New.LocField v)).injective ?_)⟩
  have htr : (evalGL v (diagEmb δ)).1.trace = algebraMap F (New.LocField v) δ.1.trace := by
    simp [evalGL, diagEmb, Matrix.trace_fin_two, adeleEval_algebraMap]
  have hdet : ((evalGL v (diagEmb δ)).det : New.LocField v) = algebraMap F (New.LocField v) (δ.det : F) := by
    simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, evalGL, diagEmb, adeleEval_algebraMap]
  simpa only [map_pow, map_mul, map_ofNat, ← htr, ← hdet] using heq

/-- The global adelic torus `adelicCent δ` is commutative for totally imaginary elliptic `δ`. -/
theorem adelicCent_comm {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) :
    ∀ a ∈ adelicCent δ, ∀ b ∈ adelicCent δ, a * b = b * a := fun a ha b hb ↦ gl2_adele_ext fun v ↦ by
  rw [map_mul, map_mul]; exact localCent_comm v ((reg_of_isTotallyImaginaryElliptic hδ).2 v)
    _ ((mem_adelicCent_iff δ a).mp ha v) _ ((mem_adelicCent_iff δ b).mp hb v)

/-- Finiteness of `M_A / (T_A ∩ K^q)` for any open compact restricted product `K`. -/
theorem finite_adelicCentMax_quot_inf_conj {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    {K : Subgroup (GL (Fin 2) (New.𝔸f F))} (K_loc : ∀ v : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField v)))
    (hK : ∀ g, g ∈ K ↔ ∀ v, evalGL v g ∈ K_loc v) (hKopen : ∀ v, IsOpen (K_loc v : Set (GL (Fin 2) (New.LocField v))))
    (hKcpt : ∀ v, IsCompact (K_loc v : Set (GL (Fin 2) (New.LocField v))))
    (hKae : ∀ᶠ v : New.FinPlace F in Filter.cofinite, K_loc v = New.localIntGL (Fin 2) v) (q : GL (Fin 2) (New.𝔸f F)) :
    Finite (↥(adelicCentMax δ) ⧸ (adelicCent δ ⊓ K.map (MulAut.conj q).toMonoidHom).subgroupOf (adelicCentMax δ)) := by
  have hreg := reg_of_isTotallyImaginaryElliptic hδ
  have h_ae (x : F) (hx : x ≠ 0) : ∀ᶠ v : New.FinPlace F in Filter.cofinite, Valued.v (algebraMap F (New.LocField v) x) = 1 := by
    filter_upwards [(New.finite_setOf_valued_val_ne_one (New.principalIdele (Units.mk0 x hx))).compl_mem_cofinite] with v hv using not_not.mp hv
  have hΔ_ae : ∀ᶠ v : New.FinPlace F in Filter.cofinite,
      Valued.v ((evalGL v (diagEmb δ)).1.trace ^ 2 - 4 * ((evalGL v (diagEmb δ)).det : New.LocField v)) = 1 := by
    filter_upwards [h_ae (δ.1.trace ^ 2 - 4 * (δ.det : F)) (sub_ne_zero.mpr hreg.1)] with v hv
    simpa [evalGL, diagEmb, Matrix.trace_fin_two, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two, adeleEval_algebraMap, map_ofNat] using hv
  let S := (Filter.mem_cofinite.mp (hKae.and ((eventually_evalGL_mem_localIntGL (diagEmb δ)).and ((h_ae 2 two_ne_zero).and (hΔ_ae.and (eventually_evalGL_mem_localIntGL q)))))).toFinset
  let TL : ∀ v, Subgroup (GL (Fin 2) (New.LocField v)) := fun v ↦ Subgroup.centralizer {evalGL v (diagEmb δ)}
  let ML : ∀ v, Subgroup (GL (Fin 2) (New.LocField v)) := fun v ↦ maxCompactSubgroup (TL v)
  have hreal (s : Finset (New.FinPlace F)) (g : ∀ v, GL (Fin 2) (New.LocField v)) : ∃ a, ∀ v, evalGL v a = if v ∈ s then g v else 1 :=
    ⟨finPlaceProdGL s g, fun v ↦ by split_ifs with hv; exact evalGL_finPlaceProdGL_of_mem hv g; exact evalGL_finPlaceProdGL_of_not_mem hv g⟩
  have hoff : ∀ v ∉ S, ML v ≤ TL v ⊓ (K_loc v).map (MulAut.conj (evalGL v q)).toMonoidHom := fun v hv ↦ by
    obtain ⟨hKv, hδv, h2v, hΔv, hqv⟩ := not_not.mp ((Set.Finite.mem_toFinset _).not.mp hv); dsimp only [ML, TL]; rw [map_ofNat] at h2v
    rw [maxCompactSubgroup_centralizer_eq_inf_localIntGL v hδv h2v hΔv, hKv]
    exact fun x ⟨hxT, hxI⟩ ↦ ⟨hxT, (restrictedFactor_mem_map_conj_iff _ _ _).mpr ((New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).mul_mem ((New.localIntGL (Fin 2) v).inv_mem hqv) hxI) hqv)⟩
  have hcard := restrictedFactor_card_stab_quot evalGL TL K_loc ML (adelicCent δ) K (adelicCentMax δ) (mem_adelicCent_iff δ) hK (mem_adelicCentMax_iff δ) hreal S q hoff
  refine Nat.finite_of_card_ne_zero (hcard ▸ Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_)
  have _ := finite_maxCompactSubgroup_quot_inf_conj v (hreg.2 v) (hKopen v) (hKcpt v) (evalGL v q); exact Nat.card_pos.ne'

private lemma finite_max_quot_K1_conj {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ)
    (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f F)) :
    Finite (↥(adelicCentMax δ) ⧸ (adelicCent δ ⊓ (K1 𝔫).map (MulAut.conj q).toMonoidHom).subgroupOf (adelicCentMax δ)) := by
  have hKae : ∀ᶠ v : New.FinPlace F in Filter.cofinite, localK1 𝔫 v = New.localIntGL (Fin 2) v := by
    have hfin : {v : New.FinPlace F | v.asIdeal ∣ 𝔫.1}.Finite :=
      Ideal.finite_factors (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)
    filter_upwards [hfin.compl_mem_cofinite] with v hv; exact localK1_eq_localIntGL_of_not_dvd_factor 𝔫 hv
  exact finite_adelicCentMax_quot_inf_conj hδ (localK1 𝔫) (mem_K1_iff_forall_evalAt_factor 𝔫)
    (isOpen_localK1_factor 𝔫) (isCompact_localK1_factor 𝔫) hKae q

private lemma quadratic_irred_of_ell {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) :
    let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C δ.1.trace * Polynomial.X + Polynomial.C (δ.det : F)
    p.Monic ∧ p.natDegree = 2 ∧ Irreducible p := by
  intro p
  have hd1 : (-(Polynomial.C δ.1.trace * Polynomial.X) + Polynomial.C (δ.det : F)).natDegree < (Polynomial.X ^ 2 : Polynomial F).natDegree := by compute_degree!
  have hp_eq : p = Polynomial.X ^ 2 + (-(Polynomial.C δ.1.trace * Polynomial.X) + Polynomial.C (δ.det : F)) := by simp only [p, sub_eq_add_neg, add_assoc]
  have hp_monic : p.Monic := hp_eq ▸ (Polynomial.monic_X_pow 2).add_of_left (Polynomial.degree_lt_degree hd1)
  have hp_deg : p.natDegree = 2 := by rw [hp_eq, Polynomial.natDegree_add_eq_left_of_natDegree_lt hd1, Polynomial.natDegree_X_pow]
  have hno_root (r : F) : p.eval r ≠ 0 := fun hr ↦ by
    have hr' : r ^ 2 - δ.1.trace * r + (δ.det : F) = 0 := by simpa [p] using hr
    obtain ⟨τ⟩ := (inferInstance : Nonempty (InfinitePlace F))
    have h1 := congrArg (realEmb τ) (show (2 * r - δ.1.trace) ^ 2 = δ.1.trace ^ 2 - 4 * (δ.det : F) by linear_combination 4 * hr')
    simp only [map_sub, map_pow, map_mul, map_ofNat] at h1; linarith [hδ τ, sq_nonneg (2 * realEmb τ r - realEmb τ δ.1.trace)]
  refine ⟨hp_monic, hp_deg, ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun a b hab ↦ ?_⟩⟩
  have ha0 : a ≠ 0 := fun h ↦ hp_monic.ne_zero (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hp_monic.ne_zero (by rw [hab, h, mul_zero])
  have hsum : a.natDegree + b.natDegree = 2 := by rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hp_deg]
  by_contra! hnu
  have hne0 (q : F[X]) (hq0 : q ≠ 0) (hnuq : ¬IsUnit q) : q.natDegree ≠ 0 := fun h ↦ hnuq (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h] at hq0 ⊢; exact Polynomial.isUnit_C.mpr (Ne.isUnit (by simpa using hq0)))
  have ha1 := hne0 a ha0 hnu.1; have hb1 := hne0 b hb0 hnu.2; have had1 : a.natDegree = 1 := by omega
  have hlc : a.coeff 1 ≠ 0 := by rw [← had1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha0
  exact hno_root (-a.coeff 0 / a.coeff 1) (by rw [hab, Polynomial.eval_mul, Polynomial.eq_X_add_C_of_natDegree_le_one had1.le]; simp [mul_div_cancel₀ _ hlc])

private lemma quad_mul_rule {S R : Type*} [CommRing S] [Ring R] [Algebra S R]
    (tr dt : S) {z : R} (hz : z * z = tr • z - dt • 1) (a₀ a₁ b₀ b₁ : S) :
    (a₀ • (1 : R) + a₁ • z) * (b₀ • 1 + b₁ • z) =
      (a₀ * b₀ - dt * (a₁ * b₁)) • 1 + (a₀ * b₁ + a₁ * b₀ + tr * (a₁ * b₁)) • z := by
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hz, smul_sub, smul_smul]; module

/-- Idele-class finiteness `Finite (T_A ⧸ (L_A ⊔ M_A))` for totally imaginary elliptic `δ`. -/
theorem finite_adelicCent_quot_sup_max {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (↥(adelicCent δ) ⧸
      (((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊔ (adelicCentMax δ).subgroupOf (adelicCent δ))) := by
  let p : Polynomial F := Polynomial.X ^ 2 - Polynomial.C δ.1.trace * Polynomial.X + Polynomial.C (δ.det : F)
  obtain ⟨hp_monic, hp_deg, hp_irred⟩ := quadratic_irred_of_ell hδ
  let K_δ := AdjoinRoot p; have : Fact (Irreducible p) := ⟨hp_irred⟩
  let pb : PowerBasis F K_δ := AdjoinRoot.powerBasis hp_monic.ne_zero
  have hdim : pb.dim = 2 := (AdjoinRoot.powerBasis_dim hp_monic.ne_zero).trans hp_deg
  have : Module.Finite F K_δ := PowerBasis.finite pb; have : NumberField K_δ := NumberField.of_module_finite F K_δ
  let b : Module.Basis (Fin 2) F K_δ := pb.basis.reindex (finCongr hdim); let α : K_δ := AdjoinRoot.root p
  have hb0 : b 0 = 1 := by simp [b, pb]
  have hb1 : b 1 = α := by simp [b, pb, α]
  have hα2 : α ^ 2 = algebraMap F K_δ δ.1.trace * α - algebraMap F K_δ (δ.det : F) := by
    have h0 := AdjoinRoot.eval₂_root p; simp only [p, eval₂_add, eval₂_sub, eval₂_pow, eval₂_mul, eval₂_X, eval₂_C] at h0
    change α ^ 2 - algebraMap F K_δ δ.1.trace * α + algebraMap F K_δ (δ.det : F) = 0 at h0; linear_combination h0
  have hα2_A : (α : New.𝔸f K_δ) * (α : New.𝔸f K_δ) =
      (algebraMap F (New.𝔸f F) δ.1.trace) • (α : New.𝔸f K_δ) - (algebraMap F (New.𝔸f F) (δ.det : F)) • (1 : New.𝔸f K_δ) := by
    have hsm (c : F) (x : New.𝔸f K_δ) : (algebraMap F (New.𝔸f F) c) • x = algebraMap K_δ (New.𝔸f K_δ) (algebraMap F K_δ c) * x := by
      rw [Algebra.smul_def, New.algebraMap_eq_finAdeleIncl, New.adeleMap_algebraMap]
    rw [← sq, ← map_pow, hα2, map_sub, map_mul, hsm, hsm, mul_one]
  let e_comb := New.isHomeomorph_adeleCombination b; let e_lin := LinearEquiv.ofBijective (New.adeleCombination b) e_comb.bijective
  let l_b : New.𝔸f K_δ →ₗ[New.𝔸f F] (Fin 2 → New.𝔸f F) := e_lin.symm
  have hl_b_cont : Continuous l_b := by
    rw [show (l_b : New.𝔸f K_δ → Fin 2 → New.𝔸f F) = e_comb.homeomorph.symm from
      funext fun x ↦ e_lin.injective (by simpa [e_lin, l_b] using (e_comb.homeomorph.apply_symm_apply x).symm)]
    exact e_comb.homeomorph.symm.continuous
  have hl_b_comb (v : Fin 2 → New.𝔸f F) : l_b (New.adeleCombination b v) = v := e_lin.symm_apply_apply v
  have hx_decomp (x : New.𝔸f K_δ) : x = l_b x 0 • (1 : New.𝔸f K_δ) + l_b x 1 • (α : New.𝔸f K_δ) := by
    conv_lhs => rw [← e_lin.apply_symm_apply x]
    change New.adeleCombination b (l_b x) = _
    simp [New.adeleCombination, Fintype.linearCombination_apply, Fin.sum_univ_two, hb0, hb1]
  have hns : ¬ (δ.1 0 1 = 0 ∧ δ.1 1 0 = 0 ∧ δ.1 0 0 = δ.1 1 1) := by
    rintro ⟨h01, h10, h00⟩; apply (reg_of_isTotallyImaginaryElliptic hδ).1
    simp [Matrix.trace_fin_two, Matrix.det_fin_two, h01, h10, h00]; ring
  obtain ⟨Q, hQ_det, hδQ⟩ := exists_conj_companion δ.1 hns
  let Q_A : GL (Fin 2) (New.𝔸f F) := diagEmb (Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ_det)
  let trA : New.𝔸f F := algebraMap F (New.𝔸f F) δ.1.trace; let dtA : New.𝔸f F := algebraMap F (New.𝔸f F) (δ.det : F)
  let C_A : Matrix (Fin 2) (Fin 2) (New.𝔸f F) := !![0, -dtA; 1, trA]
  have hQA_conj : Q_A⁻¹.1 * (diagEmb δ).1 * Q_A.1 = C_A := by
    let Q' : GL (Fin 2) F := Matrix.GeneralLinearGroup.mkOfDetNeZero Q hQ_det
    have hQQ : Q'⁻¹.1 * Q'.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 : Q'⁻¹.1 * δ.1 * Q'.1 = !![0, -(δ.det : F); 1, δ.1.trace] := by
      calc Q'⁻¹.1 * δ.1 * Q'.1 = Q'⁻¹.1 * (Q'.1 * !![0, -δ.1.det; 1, δ.1.trace]) := by rw [mul_assoc, show Q'.1 = Q from rfl, hδQ]
        _ = _ := by rw [← mul_assoc, hQQ, one_mul, Matrix.GeneralLinearGroup.val_det_apply]
    refine Matrix.ext fun i j ↦ ?_; have h2 := congrArg (fun m ↦ algebraMap F (New.𝔸f F) (m i j)) h1
    fin_cases i <;> fin_cases j <;> simpa [Q_A, Q', diagEmb, C_A, trA, dtA, Matrix.mul_apply, Fin.sum_univ_two, ← map_inv] using h2
  have hδA2 : (diagEmb δ).1 * (diagEmb δ).1 = trA • (diagEmb δ).1 - dtA • 1 := by
    have hδF : δ.1 * δ.1 = δ.1.trace • δ.1 - (δ.det : F) • 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring
    refine Matrix.ext fun i j ↦ ?_
    simpa only [trA, dtA, diagEmb, Matrix.GeneralLinearGroup.map_apply, Matrix.map_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, map_sub,
      map_add, map_mul, apply_ite (algebraMap F (New.𝔸f F)), map_one, map_zero] using congrArg (fun m ↦ algebraMap F (New.𝔸f F) (m i j)) hδF
  let Φ : New.𝔸f K_δ →+* Matrix (Fin 2) (Fin 2) (New.𝔸f F) :=
    { toFun := fun x ↦ l_b x 0 • (1 : Matrix (Fin 2) (Fin 2) (New.𝔸f F)) + l_b x 1 • (diagEmb δ).1
      map_one' := by
        have h1 : (1 : New.𝔸f K_δ) = New.adeleCombination b ![1, 0] := by simp [New.adeleCombination, Fintype.linearCombination_apply, Fin.sum_univ_two, hb0]
        rw [h1, hl_b_comb]; simp
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [map_add, Pi.add_apply, add_smul]; abel
      map_mul' := fun x y ↦ by
        have hxy : x * y = New.adeleCombination b ![l_b x 0 * l_b y 0 - dtA * (l_b x 1 * l_b y 1), l_b x 0 * l_b y 1 + l_b x 1 * l_b y 0 + trA * (l_b x 1 * l_b y 1)] := by
          conv_lhs => rw [hx_decomp x, hx_decomp y, quad_mul_rule trA dtA hα2_A]
          simp [New.adeleCombination, Fintype.linearCombination_apply, Fin.sum_univ_two, hb0, hb1]
        rw [hxy, hl_b_comb]; exact (quad_mul_rule trA dtA hδA2 _ _ _ _).symm }
  let Ψ : Matrix (Fin 2) (Fin 2) (New.𝔸f F) → New.𝔸f K_δ := fun M ↦ New.adeleCombination b ![(Q_A⁻¹.1 * M * Q_A.1) 0 0, (Q_A⁻¹.1 * M * Q_A.1) 1 0]
  have hΨΦ (x : New.𝔸f K_δ) : Ψ (Φ x) = x := by
    have hQQ : Q_A⁻¹.1 * Q_A.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hconj : Q_A⁻¹.1 * Φ x * Q_A.1 = l_b x 0 • 1 + l_b x 1 • C_A := by
      simp only [Φ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, hQQ, hQA_conj]
    calc Ψ (Φ x) = New.adeleCombination b ![l_b x 0, l_b x 1] := by dsimp only [Ψ]; rw [hconj]; simp [C_A]
      _ = x := by simp [New.adeleCombination, Fintype.linearCombination_apply, Fin.sum_univ_two, hb0, hb1]; exact (hx_decomp x).symm
  have hΦΨ {M : Matrix (Fin 2) (Fin 2) (New.𝔸f F)} (hM : M * (diagEmb δ).1 = (diagEmb δ).1 * M) : Φ (Ψ M) = M := by
    let B := Q_A⁻¹.1 * M * Q_A.1; have hQQ : Q_A.1 * Q_A⁻¹.1 = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hBC : B * C_A = C_A * B := by
      rw [show B * C_A = Q_A⁻¹.1 * (M * (Q_A.1 * Q_A⁻¹.1) * (diagEmb δ).1) * Q_A.1 by simp only [B, ← hQA_conj, mul_assoc],
        hQQ, mul_one, hM, show Q_A⁻¹.1 * ((diagEmb δ).1 * M) * Q_A.1 = Q_A⁻¹.1 * ((diagEmb δ).1 * (Q_A.1 * Q_A⁻¹.1) * M) * Q_A.1 by rw [hQQ, mul_one]]
      simp only [B, ← hQA_conj, mul_assoc]
    have h01 : B 0 1 = B 1 0 * (-dtA) := by have hc := congrFun (congrFun hBC 0) 0; simp [C_A, Matrix.mul_apply, Fin.sum_univ_two] at hc; rw [hc]; ring
    have h11 : B 1 1 = B 0 0 + B 1 0 * trA := by have hc := congrFun (congrFun hBC 1) 0; simp [C_A, Matrix.mul_apply, Fin.sum_univ_two] at hc; rw [hc, mul_comm]
    have hB_eq : B = B 0 0 • 1 + B 1 0 • C_A := by refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;> simp [C_A, h01, h11]
    change l_b (New.adeleCombination b _) 0 • 1 + l_b (New.adeleCombination b _) 1 • (diagEmb δ).1 = M; rw [hl_b_comb]
    calc B 0 0 • 1 + B 1 0 • (diagEmb δ).1 = Q_A.1 * (B 0 0 • 1 + B 1 0 • C_A) * Q_A⁻¹.1 := by
          simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, ← hQA_conj, mul_assoc, hQQ, ← mul_assoc Q_A.1 Q_A⁻¹.1, one_mul]
      _ = M := by rw [← hB_eq]; simp only [B, mul_assoc]; rw [hQQ, mul_one, ← mul_assoc, hQQ, one_mul]
  have hcomm_t (t : adelicCent δ) : t.1.1 * (diagEmb δ).1 = (diagEmb δ).1 * t.1.1 := congrArg Units.val (t.2 (diagEmb δ) rfl).symm
  have hcomm_inv (t : adelicCent δ) : t.1⁻¹.1 * (diagEmb δ).1 = (diagEmb δ).1 * t.1⁻¹.1 := hcomm_t t⁻¹
  let e_torus : (New.𝔸f K_δ)ˣ ≃* adelicCent δ :=
    { toFun := fun u ↦ ⟨⟨Φ u.1, Φ u⁻¹.1, by rw [← map_mul, Units.mul_inv, map_one], by rw [← map_mul, Units.inv_mul, map_one]⟩,
        Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by
          rw [Set.mem_singleton_iff.mp h]; refine Units.ext ?_
          change (diagEmb δ).1 * (l_b u.1 0 • 1 + l_b u.1 1 • (diagEmb δ).1) = (l_b u.1 0 • 1 + l_b u.1 1 • (diagEmb δ).1) * (diagEmb δ).1
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]⟩
      invFun := fun t ↦ ⟨Ψ t.1.1, Ψ t.1⁻¹.1,
        by rw [← hΨΦ (Ψ t.1.1 * Ψ t.1⁻¹.1), map_mul, hΦΨ (hcomm_t t), hΦΨ (hcomm_inv t), Units.mul_inv, ← map_one Φ, hΨΦ],
        by rw [← hΨΦ (Ψ t.1⁻¹.1 * Ψ t.1.1), map_mul, hΦΨ (hcomm_inv t), hΦΨ (hcomm_t t), Units.inv_mul, ← map_one Φ, hΨΦ]⟩
      left_inv := fun u ↦ Units.ext (hΨΦ u.1)
      right_inv := fun t ↦ Subtype.ext (Units.ext (hΦΨ (hcomm_t t)))
      map_mul' := fun u₁ u₂ ↦ Subtype.ext (Units.ext (map_mul Φ u₁.1 u₂.1)) }
  have hΦ_cont : Continuous Φ := (((continuous_apply 0).comp hl_b_cont).smul continuous_const).add (((continuous_apply 1).comp hl_b_cont).smul continuous_const)
  have he_cont : Continuous e_torus := Continuous.subtype_mk (Units.continuous_iff.mpr
    ⟨by change Continuous fun u : (New.𝔸f K_δ)ˣ ↦ Φ u.1; exact hΦ_cont.comp Units.continuous_val,
     by change Continuous fun u : (New.𝔸f K_δ)ˣ ↦ Φ u⁻¹.1; exact hΦ_cont.comp (Units.continuous_val.comp continuous_inv)⟩) _
  have hprin_mem (x : K_δˣ) : e_torus (New.principalIdele x) ∈ ((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) := by
    have h_repr (y : K_δ) : Φ (y : New.𝔸f K_δ) = (b.repr y 0 • 1 + b.repr y 1 • δ.1).map (algebraMap F (New.𝔸f F)) := by
      change l_b (y : New.𝔸f K_δ) 0 • 1 + l_b (y : New.𝔸f K_δ) 1 • (diagEmb δ).1 = _
      rw [← New.adeleCombination_repr b y, hl_b_comb]; refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Pi.map_apply, diagEmb, Matrix.GeneralLinearGroup.map_apply, map_add]
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    have hmul (A B : Matrix (Fin 2) (Fin 2) F) (hAB : A.map (algebraMap F (New.𝔸f F)) * B.map (algebraMap F (New.𝔸f F)) = 1) : A * B = 1 :=
      Matrix.ext fun i j ↦ algebraMap_finAdele_injective (F := F) (by
        rw [← Matrix.map_mul] at hAB; simpa [Matrix.one_apply, apply_ite (algebraMap F (New.𝔸f F))] using congrFun (congrFun hAB i) j)
    have hprod (a b : K_δˣ) (hab : a * b = 1) : Φ (a.1 : New.𝔸f K_δ) * Φ (b.1 : New.𝔸f K_δ) = 1 := by
      have h1 : e_torus (New.principalIdele a) * e_torus (New.principalIdele b) = 1 := by rw [← map_mul, ← map_mul, hab, map_one, map_one]
      simpa [e_torus] using congrArg (fun z : adelicCent δ ↦ z.1.1) h1
    have hp1 := hprod x x⁻¹ (mul_inv_cancel x); have hp2 := hprod x⁻¹ x (inv_mul_cancel x)
    rw [h_repr x.1, h_repr x⁻¹.1] at hp1 hp2
    let t₀ : GL (Fin 2) F := ⟨_, _, hmul _ _ hp1, hmul _ _ hp2⟩
    have ht₀_eq : diagEmb t₀ = (e_torus (New.principalIdele x)).1 := Units.ext (h_repr x.1).symm
    exact ⟨t₀, diagEmb_injective (by rw [map_mul, map_mul, ht₀_eq]; exact ((e_torus _).2 (diagEmb δ) rfl).symm), ht₀_eq⟩
  let H₀ : Subgroup (adelicCent δ) := ((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊔ (adelicCentMax δ).subgroupOf (adelicCent δ)
  let H : Subgroup (New.𝔸f K_δ)ˣ := H₀.comap e_torus.toMonoidHom
  have hK1_le_M : (K1 𝔫).subgroupOf (adelicCent δ) ≤ (adelicCentMax δ).subgroupOf (adelicCent δ) :=
    fun ⟨_, htT⟩ htK ↦ inf_K1_conj_le_max δ 𝔫 1 ⟨htT, by simpa using Subgroup.mem_subgroupOf.mp htK⟩
  have hH_open : H.IsOpen := (Subgroup.isOpen_mono (hK1_le_M.trans le_sup_right)
    ((isOpen_level1 F (by simpa [Ideal.zero_eq_bot] using nonZeroDivisors.ne_zero 𝔫.2)).preimage continuous_subtypeVal)).preimage he_cont
  have _ : H.FiniteIndex := New.finiteIndex_idele_subgroup_of_isOpen H hH_open fun x _ ↦ Subgroup.mem_sup_left (hprin_mem x)
  exact Finite.of_equiv ((New.𝔸f K_δ)ˣ ⧸ H)
    { toFun := Quotient.map' e_torus fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr (by simpa [H, Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp h)
      invFun := Quotient.map' e_torus.symm fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr
        (by change e_torus (e_torus.symm _⁻¹ * e_torus.symm _) ∈ H₀; simpa [map_mul, map_inv] using QuotientGroup.leftRel_apply.mp h)
      left_inv := fun q ↦ by induction q using Quotient.inductionOn' with | h _ => simp
      right_inv := fun q ↦ by induction q using Quotient.inductionOn' with | h _ => simp }

/-- `Finite ((L_A ⊓ M_A) ⧸ Z_A)` for `K₁(𝔫)`. -/
theorem finite_adelicCent_quot_LM {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (𝔫 : (Ideal (𝓞 F))⁰) :
    Finite (↥((elemCentralizer δ).map diagEmb ⊓ adelicCentMax δ) ⧸
      ((gl2CenterUnitsIn 𝔫).map diagEmb).subgroupOf ((elemCentralizer δ).map diagEmb ⊓ adelicCentMax δ)) := by
  let L_A := (elemCentralizer δ).map diagEmb; let M_A := adelicCentMax δ; let Z_A := (gl2CenterUnitsIn 𝔫).map diagEmb
  have hZ_L : gl2CenterUnitsIn 𝔫 ≤ elemCentralizer δ := fun x ⟨⟨a, ha⟩, _⟩ ↦ by
    rw [← ha]; exact Units.ext (Matrix.ext fun i j ↦ by simp [Matrix.GeneralLinearGroup.coe_scalar, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm])
  have hZ_LK : Z_A ≤ L_A ⊓ K1 𝔫 := by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, hZ_L hz, rfl⟩, hz.2⟩
  have hLK_LM : L_A ⊓ K1 𝔫 ≤ L_A ⊓ M_A := fun t ⟨htL, htK⟩ ↦
    ⟨htL, inf_K1_conj_le_max δ 𝔫 1 ⟨elemCentralizer_le_adelicCent δ htL, by simpa using htK⟩⟩
  have _ : Finite (↥((L_A ⊓ K1 𝔫).subgroupOf (L_A ⊓ M_A)) ⧸
      (Z_A.subgroupOf (L_A ⊓ M_A)).subgroupOf ((L_A ⊓ K1 𝔫).subgroupOf (L_A ⊓ M_A))) := by
    have _ := finite_gl2_toroidal_stab 𝔫 hδ 1
    let S := elemCentralizer δ ⊓ ((K1 𝔫).map (MulAut.conj 1).toMonoidHom).comap diagEmb
    let φ : (S ⧸ (gl2CenterUnitsIn 𝔫).subgroupOf S) →
        (↥((L_A ⊓ K1 𝔫).subgroupOf (L_A ⊓ M_A)) ⧸ (Z_A.subgroupOf (L_A ⊓ M_A)).subgroupOf ((L_A ⊓ K1 𝔫).subgroupOf (L_A ⊓ M_A))) :=
      Quotient.map' (fun s ↦ ⟨⟨diagEmb s.1, hLK_LM ⟨⟨s.1, s.2.1, rfl⟩, by simpa using s.2.2⟩⟩, ⟨⟨s.1, s.2.1, rfl⟩, by simpa using s.2.2⟩⟩)
        fun a b h ↦ QuotientGroup.leftRel_apply.mpr ⟨(a⁻¹ * b).1, Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h), by simp⟩
    refine Finite.of_surjective φ fun q ↦ ?_; induction q using Quotient.inductionOn' with | h t =>
    obtain ⟨⟨l, hl, hlt⟩, htK⟩ := t.2
    exact ⟨QuotientGroup.mk ⟨l, hl, by simpa [hlt] using htK⟩, QuotientGroup.eq.mpr ⟨1, (gl2CenterUnitsIn 𝔫).one_mem, by simp [hlt]⟩⟩
  have _ : Finite (↥(L_A ⊓ M_A) ⧸ (L_A ⊓ K1 𝔫).subgroupOf (L_A ⊓ M_A)) := by
    have _ := finite_max_quot_K1_conj hδ 𝔫 1
    let inc : (↥(L_A ⊓ M_A) ⧸ (L_A ⊓ K1 𝔫).subgroupOf (L_A ⊓ M_A)) →
        (↥M_A ⧸ (adelicCent δ ⊓ (K1 𝔫).map (MulAut.conj 1).toMonoidHom).subgroupOf M_A) :=
      Quotient.map' (fun t ↦ ⟨t.1, t.2.2⟩) fun a b h ↦ by
        have h' := Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)
        exact QuotientGroup.leftRel_apply.mpr ⟨elemCentralizer_le_adelicCent δ h'.1, by simpa using h'.2⟩
    refine Finite.of_injective inc fun a b h ↦ ?_; induction a using Quotient.inductionOn' with | h a =>
    induction b using Quotient.inductionOn' with | h b =>
    exact QuotientGroup.eq.mpr ⟨L_A.mul_mem (L_A.inv_mem a.2.1) b.2.1, by simpa using (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h)).2⟩
  exact finite_quot_of_le (A := Z_A.subgroupOf (L_A ⊓ M_A)) (B := (L_A ⊓ K1 𝔫).subgroupOf (L_A ⊓ M_A)) (fun _ h ↦ hZ_LK h)

/-- `Finite ((L_A ⊓ (T_A ⊓ K₁(𝔫)^q)) ⧸ Z_A)` for any `q : GL₂(𝔸_F^f)`. -/
theorem finite_adelicCent_quot_LU {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f F)) :
    Finite (↥((elemCentralizer δ).map diagEmb ⊓ (adelicCent δ ⊓ (K1 𝔫).map (MulAut.conj q).toMonoidHom)) ⧸
      ((gl2CenterUnitsIn 𝔫).map diagEmb).subgroupOf _) := by
  let L_A := (elemCentralizer δ).map diagEmb; let M_A := adelicCentMax δ
  let Z_A := (gl2CenterUnitsIn 𝔫).map diagEmb; let U_q := adelicCent δ ⊓ (K1 𝔫).map (MulAut.conj q).toMonoidHom
  have _ := finite_adelicCent_quot_LM hδ 𝔫; have hLU_LM : L_A ⊓ U_q ≤ L_A ⊓ M_A := fun t ⟨htL, htU⟩ ↦ ⟨htL, inf_K1_conj_le_max δ 𝔫 q htU⟩
  let inc : (↥(L_A ⊓ U_q) ⧸ Z_A.subgroupOf (L_A ⊓ U_q)) → (↥(L_A ⊓ M_A) ⧸ Z_A.subgroupOf (L_A ⊓ M_A)) :=
    Quotient.map' (fun t ↦ ⟨t.1, hLU_LM t.2⟩) fun _ _ h ↦ QuotientGroup.leftRel_apply.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h))
  refine Finite.of_injective inc fun a b h ↦ ?_; induction a using Quotient.inductionOn' with | h _ =>
  induction b using Quotient.inductionOn' with | h _ => exact QuotientGroup.eq.mpr (Subgroup.mem_subgroupOf.mp (QuotientGroup.eq.mp h))

/-- Finiteness of the double-coset fiber `T_A ⧸ (L_A ⊔ (T_A ⊓ K₁(𝔫)^q))`. -/
theorem finite_adelicCent_quot_fib {δ : GL (Fin 2) F} (hδ : IsTotallyImaginaryElliptic δ) (𝔫 : (Ideal (𝓞 F))⁰) (q : GL (Fin 2) (New.𝔸f F)) :
    Finite (↥(adelicCent δ) ⧸ (((elemCentralizer δ).map diagEmb).subgroupOf (adelicCent δ) ⊔
      (adelicCent δ ⊓ (K1 𝔫).map (MulAut.conj q).toMonoidHom).subgroupOf (adelicCent δ))) := by
  let T_A := adelicCent δ; let L' := ((elemCentralizer δ).map diagEmb).subgroupOf T_A
  let M' := (adelicCentMax δ).subgroupOf T_A; let U' := (T_A ⊓ (K1 𝔫).map (MulAut.conj q).toMonoidHom).subgroupOf T_A
  have hUM : U' ≤ M' := fun _ ht ↦ inf_K1_conj_le_max δ 𝔫 q ht
  have _ := finite_adelicCent_quot_sup_max hδ 𝔫; have _ := finite_max_quot_K1_conj hδ 𝔫 q
  have _ : Finite (↥(L' ⊔ M') ⧸ (L' ⊔ U').subgroupOf (L' ⊔ M')) := by
    let LM_prod : Subgroup T_A :=
      { carrier := {x | ∃ l ∈ L', ∃ m ∈ M', l * m = x}
        one_mem' := ⟨1, L'.one_mem, 1, M'.one_mem, one_mul 1⟩
        mul_mem' := fun ⟨l₁, hl₁, m₁, hm₁, h1⟩ ⟨l₂, hl₂, m₂, hm₂, h2⟩ ↦ ⟨l₁ * l₂, L'.mul_mem hl₁ hl₂, m₁ * m₂, M'.mul_mem hm₁ hm₂, by
          rw [← h1, ← h2]; exact Subtype.ext (by simp only [Subgroup.coe_mul]; rw [mul_assoc, mul_assoc]; congr 1; rw [← mul_assoc, adelicCent_comm hδ l₂.1 l₂.2 m₁.1 m₁.2, mul_assoc])⟩
        inv_mem' := fun ⟨l, hl, m, hm, h1⟩ ↦ ⟨l⁻¹, L'.inv_mem hl, m⁻¹, M'.inv_mem hm, by
          rw [← h1]; exact Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev]; exact adelicCent_comm hδ l⁻¹.1 (T_A.inv_mem l.2) m⁻¹.1 (T_A.inv_mem m.2))⟩ }
    have hsup_le : L' ⊔ M' ≤ LM_prod := sup_le (fun l hl ↦ ⟨l, hl, 1, M'.one_mem, mul_one l⟩) (fun m hm ↦ ⟨1, L'.one_mem, m, hm, one_mul m⟩)
    let φ : (↥(adelicCentMax δ) ⧸ (T_A ⊓ (K1 𝔫).map (MulAut.conj q).toMonoidHom).subgroupOf (adelicCentMax δ)) →
        (↥(L' ⊔ M') ⧸ (L' ⊔ U').subgroupOf (L' ⊔ M')) :=
      Quotient.map' (fun m ↦ ⟨⟨m.1, m.2.1⟩, Subgroup.mem_sup_right m.2⟩) fun _ _ h ↦
        QuotientGroup.leftRel_apply.mpr (Subgroup.mem_sup_right (Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp h)))
    refine Finite.of_surjective φ fun x ↦ ?_; induction x using Quotient.inductionOn' with | h lm =>
    obtain ⟨l, hl, m, hm, hlm⟩ := hsup_le lm.2; refine ⟨QuotientGroup.mk ⟨m.1, hm⟩, QuotientGroup.eq.mpr ?_⟩
    change m⁻¹ * lm.1 ∈ L' ⊔ U'
    rw [← hlm, show m⁻¹ * (l * m) = l from Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; rw [adelicCent_comm hδ l.1 l.2 m.1 m.2, inv_mul_cancel_left])]
    exact Subgroup.mem_sup_left hl
  exact finite_quot_of_le (sup_le_sup_left hUM L')

end EllipticTorus
end Lib.HilbertGalois
