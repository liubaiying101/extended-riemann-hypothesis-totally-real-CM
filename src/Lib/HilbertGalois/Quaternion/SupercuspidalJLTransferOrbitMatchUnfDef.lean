module

public import Lib.HilbertGalois.Quaternion.IndefTraceMatchUnfold
public import Lib.HilbertGalois.Quaternion.QuatToroidalCentralizer
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferEmbed
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchDefs
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinGL
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSplit
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchFinSupport
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfDefBase
public import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchUnfold
import Lib.HilbertGalois.Quaternion.QuatOrbitalFiber
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferClassBij
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchAbs
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchConj
import Lib.HilbertGalois.Quaternion.SupercuspidalJLTransferOrbitMatchLoc
import Mathlib.Tactic.Lemma

/-!
# Definite orbital unfolding (`orbital_def_elliptic_unfold` and `orbital_def_split_vanish`)

Unfolds the definite orbital sum on `D_∞` along `quatProductEquiv` into away `κ`-weights times
either `localGL2TreeOrbitalFn` (elliptic at `v₀`) or `localGL2SplitOrbitalFn` (split at `v₀`).
-/

@[expose] public section
noncomputable section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField Lib.HilbertModularForms Matrix
open scoped Classical Quaternion Matrix nonZeroDivisors NumberField

namespace Lib.HilbertGalois.SJL

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

private lemma def_orbital_rew_setup
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat) (v₀ : New.FinPlace F)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (m : ℕ) (hm : quatNeatDepth v₀ ≤ m) (K' K₀ : Subgroup D_inf.QuatAdelic)
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (f_v₀ : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hf_supp : ∀ g, f_v₀ g ≠ 0 → g ∈ New.localIntGL (Fin 2) v₀)
    (hf_biinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_v₀ (u * g) = f_v₀ g ∧ f_v₀ (g * u) = f_v₀ g)
    (hf_conj : ∀ k ∈ New.localIntGL (Fin 2) v₀, ∀ g, f_v₀ (k⁻¹ * g * k) = f_v₀ g)
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ)
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    {δ : D_inf.Carrierˣ} :
    let ι₁ := awayEmb D_inf v₀
    let ι₂ := locEmbGL D_inf v₀ (φ_inf v₀)
    let K₁ := K_away_inf D_inf v₀ K₀
    let J₂ := New.localCongruence (Fin 2) v₀ m
    let K₂ := New.localIntGL (Fin 2) v₀
    let φ₁ := fun g₁ : quatAwaySubgroup D_inf v₀ ↦ φ_away (g₁⁻¹ * ι₁ δ * g₁)
    let φ₂ := fun g₂ : GL (Fin 2) (New.LocField v₀) ↦ f_v₀ (g₂⁻¹ * ι₂ δ * g₂)
    (∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ),
        ((quatEllStabCard D_inf K₀ δ q.out : ℂ)⁻¹) *
          defTestFn D_inf v₀ (φ_inf v₀) φ_away f_v₀ (q.out⁻¹ * D_inf.diagEmb δ * q.out) =
      ∑' q : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ)),
        φ₁ q.out.1 * φ₂ q.out.2) ∧
    (∀ t ∈ elemCentralizer δ, ∀ g, φ₁ (ι₁ t * g) = φ₁ g) ∧
    (∀ u ∈ K₁, ∀ g, φ₁ (g * u) = φ₁ g) ∧
    (∀ t ∈ Subgroup.centralizer ({ι₂ δ} : Set _), ∀ g, φ₂ (t * g) = φ₂ g) ∧
    (∀ t ∈ Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ K₂, ∀ g, φ₂ (g * t) = φ₂ g) ∧
    Set.Finite {q : Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ)) |
      φ₁ q.out.1 * φ₂ q.out.2 ≠ 0} := by
  intro ι₁ ι₂ K₁ J₂ K₂ φ₁ φ₂
  let e := defProdEquiv' D_inf v₀ (φ_inf v₀)
  have hK₀ : K₀ = (K₁.prod J₂).comap e.toMonoidHom :=
    Subgroup.ext fun u ↦ (mem_K₀_iff_product D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀ u).trans Iff.rfl
  have hφ : IsQuatTestFn D_inf K₀ (defTestFn D_inf v₀ (φ_inf v₀) φ_away f_v₀) :=
    isQuatTestFn_defTestFn D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hK'_away hK₀_char hmax_v₀
      haway_l haway_r haway_fin hf_supp hf_biinv
  have hφ₁_T : ∀ t ∈ elemCentralizer δ, ∀ g, φ₁ (ι₁ t * g) = φ₁ g := fun t ht g ↦ by
    dsimp [φ₁]
    have hcm : t⁻¹ * δ * t = δ := by rw [mul_assoc, ht.symm, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [_root_.mul_inv_rev, mul_assoc g⁻¹ (ι₁ t)⁻¹ (ι₁ δ),
      mul_assoc g⁻¹ ((ι₁ t)⁻¹ * ι₁ δ) (ι₁ t * g), ← mul_assoc ((ι₁ t)⁻¹ * ι₁ δ) (ι₁ t) g,
      ← map_inv, ← map_mul, ← map_mul, hcm, ← mul_assoc g⁻¹ (ι₁ δ) g]
  have hφ₁_K : ∀ u ∈ K₁, ∀ g, φ₁ (g * u) = φ₁ g := fun u hu g ↦ by
    dsimp [φ₁]
    rw [_root_.mul_inv_rev, mul_assoc u⁻¹ g⁻¹ (ι₁ δ), mul_assoc u⁻¹ (g⁻¹ * ι₁ δ) (g * u),
      haway_l _ (K₁.inv_mem hu), ← mul_assoc (g⁻¹ * ι₁ δ) g u, haway_r _ hu]
  have hφ₂_T : ∀ t ∈ Subgroup.centralizer ({ι₂ δ} : Set _), ∀ g, φ₂ (t * g) = φ₂ g := fun t ht g ↦ by
    dsimp [φ₂]
    have hcm : t * ι₂ δ = ι₂ δ * t := (Subgroup.mem_centralizer_iff.mp ht _ rfl).symm
    have hinv : t⁻¹ * ι₂ δ * t = ι₂ δ := by rw [mul_assoc, ← hcm, ← mul_assoc, inv_mul_cancel, one_mul]
    rw [_root_.mul_inv_rev, mul_assoc g⁻¹ t⁻¹ (ι₂ δ), mul_assoc g⁻¹ (t⁻¹ * ι₂ δ) (t * g),
      ← mul_assoc (t⁻¹ * ι₂ δ) t g, hinv, ← mul_assoc g⁻¹ (ι₂ δ) g]
  have hφ₂_K : ∀ u ∈ Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ K₂, ∀ g, φ₂ (g * u) = φ₂ g := by
    let H_good : Subgroup (GL (Fin 2) (New.LocField v₀)) :=
      { carrier := {u | ∀ g, φ₂ (g * u) = φ₂ g}
        mul_mem' := fun hx hy g ↦ by rw [← mul_assoc, hy, hx]
        one_mem' := fun g ↦ by rw [mul_one]
        inv_mem' := fun {x} hx g ↦ (hx (g * x⁻¹)).symm.trans (by rw [mul_assoc, inv_mul_cancel, mul_one]) }
    have hle : Subgroup.center (GL (Fin 2) (New.LocField v₀)) ⊔ K₂ ≤ H_good := by
      refine sup_le (fun u hu g ↦ ?_) (fun u hu g ↦ ?_)
      · dsimp [φ₂]
        have hcm : (g⁻¹ * ι₂ δ * g) * u = u * (g⁻¹ * ι₂ δ * g) :=
          Subgroup.mem_center_iff.mp hu (g⁻¹ * ι₂ δ * g)
        rw [_root_.mul_inv_rev, mul_assoc u⁻¹ g⁻¹ (ι₂ δ), mul_assoc u⁻¹ (g⁻¹ * ι₂ δ) (g * u),
          ← mul_assoc (g⁻¹ * ι₂ δ) g u, ← mul_assoc u⁻¹ (g⁻¹ * ι₂ δ * g) u,
          mul_assoc u⁻¹ (g⁻¹ * ι₂ δ * g) u, hcm, ← mul_assoc u⁻¹ u (g⁻¹ * ι₂ δ * g),
          inv_mul_cancel, one_mul]
      · dsimp [φ₂]
        rw [_root_.mul_inv_rev, mul_assoc u⁻¹ g⁻¹ (ι₂ δ), mul_assoc u⁻¹ (g⁻¹ * ι₂ δ) (g * u),
          ← mul_assoc (g⁻¹ * ι₂ δ) g u, ← mul_assoc u⁻¹ (g⁻¹ * ι₂ δ * g) u]
        exact hf_conj u hu (g⁻¹ * ι₂ δ * g)
    exact fun u hu ↦ hle hu
  have hP : quatProjCentralizer D_inf K₀ δ = elemCentralizer δ :=
    quatProjCentralizer_def_eq_elemCentralizer D_inf v₀ φ_inf hm K' K₀ hK₀_le
      (fun u hu ↦ hK₀_char u hu) δ
  have he_rel (g₁ g₂ : D_inf.QuatAdelic) :
      (quatEllDoubleCosetSetoid D_inf K₀ δ).r g₁ g₂ ↔
        (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ)).r (e g₁) (e g₂) := by
    constructor
    · intro hrel; obtain ⟨t, u, h⟩ := hrel
      have hu : e u.1 ∈ K₁.prod J₂ := by
        let x := u.1; have hx : x ∈ K₀ := u.2
        rw [hK₀, Subgroup.mem_comap] at hx; exact hx
      refine ⟨⟨t.1, hP ▸ t.2⟩, ⟨e u.1, hu⟩, ?_⟩
      rw [h]; simp only [map_mul]; rfl
    · intro hrel; obtain ⟨t, u, h⟩ := hrel
      have he_diag : (ι₁.prod ι₂) t.1 = e (D_inf.diagEmb t.1) := rfl
      refine ⟨⟨t.1, hP.symm ▸ t.2⟩,
        ⟨e.symm u.1, show e.symm u.1 ∈ K₀ by rw [hK₀, Subgroup.mem_comap]; change e (e.symm u.1) ∈ _; rw [e.apply_symm_apply]; exact u.2⟩,
        e.injective ?_⟩
      simpa only [map_mul, e.apply_symm_apply, ← he_diag] using h
  let eQ : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ) ≃
      Quotient (sjlDoubleCoset (ι₁.prod ι₂) (K₁.prod J₂) (elemCentralizer δ)) :=
    { toFun := Quotient.lift (fun g ↦ Quotient.mk _ (e g)) fun _ _ h ↦ Quotient.sound ((he_rel _ _).mp h)
      invFun := Quotient.lift (fun p ↦ Quotient.mk _ (e.symm p)) fun _ _ h ↦
        Quotient.sound ((he_rel _ _).mpr (by simpa using h))
      left_inv q := Quotient.inductionOn q fun g ↦ by dsimp; rw [e.symm_apply_apply]
      right_inv p := Quotient.inductionOn p fun x ↦ by dsimp; rw [e.apply_symm_apply] }
  have heQ_eq (q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ)) :
      defTestFn D_inf v₀ (φ_inf v₀) φ_away f_v₀ (q.out⁻¹ * D_inf.diagEmb δ * q.out) =
        φ₁ (eQ q).out.1 * φ₂ (eQ q).out.2 := by
    have hmk : eQ q = Quotient.mk _ (e q.out) := by
      conv_lhs => rw [← Quotient.out_eq q]
      dsimp [eQ]
    obtain ⟨t, u, hu⟩ := Quotient.exact (hmk.symm.trans (Quotient.out_eq (eQ q)).symm)
    have hprod_eq (x : D_inf.QuatAdelic) :
        defTestFn D_inf v₀ (φ_inf v₀) φ_away f_v₀ (x⁻¹ * D_inf.diagEmb δ * x) =
          φ₁ (e x).1 * φ₂ (e x).2 := by
      have hf1 : (quatProductEquiv D_inf v₀ (x⁻¹ * D_inf.diagEmb δ * x)).1 = (e x).1⁻¹ * ι₁ δ * (e x).1 := by
        change (e (x⁻¹ * D_inf.diagEmb δ * x)).1 = _; rw [map_mul, map_mul, map_inv]; rfl
      have hf2 : Units.map (φ_inf v₀).toMonoidHom
          (D_inf.evalAt v₀ (x⁻¹ * D_inf.diagEmb δ * x)) = (e x).2⁻¹ * ι₂ δ * (e x).2 := by
        change (e (x⁻¹ * D_inf.diagEmb δ * x)).2 = _; rw [map_mul, map_mul, map_inv]; rfl
      dsimp [defTestFn, φ₁, φ₂]; rw [hf1]; congr 2
    have hK₂_mem_of_J₂ : ∀ u ∈ J₂, u ∈ K₂ := fun u hu ↦ (New.mem_localCongruence.mp hu).1
    rw [hprod_eq, hu]
    change φ₁ ((e q.out).1) * φ₂ ((e q.out).2) =
      φ₁ (ι₁ t.1 * (e q.out).1 * u.1.1) * φ₂ (ι₂ t.1 * (e q.out).2 * u.1.2)
    rw [hφ₁_K u.1.1 u.2.1, hφ₁_T t.1 t.2,
      hφ₂_K u.1.2 (Subgroup.mem_sup_right (hK₂_mem_of_J₂ u.1.2 u.2.2)),
      hφ₂_T (ι₂ t.1) (Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
        rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ * t.1 = t.1 * δ from t.2.symm])]
  have hsupp₀ := finite_def_ell_support D_inf hdef K₀ hK₀_open hK₀_cpt hφ δ
  refine ⟨?_, hφ₁_T, hφ₁_K, hφ₂_T, hφ₂_K, ?_⟩
  · rw [← Equiv.tsum_eq eQ]
    refine tsum_congr fun q ↦ ?_
    rw [quatEllStabCard_eq_one_of_neat D_inf K₀ hneat δ q.out, Nat.cast_one, inv_one, one_mul, heQ_eq q]
  · refine (hsupp₀.image eQ).subset fun p hp ↦ ⟨eQ.symm p, ?_, eQ.apply_symm_apply p⟩
    have hq := heQ_eq (eQ.symm p)
    rw [eQ.apply_symm_apply] at hq
    change defTestFn D_inf v₀ (φ_inf v₀) φ_away f_v₀ ((eQ.symm p).out⁻¹ * D_inf.diagEmb δ * (eQ.symm p).out) ≠ 0
    rw [hq]; exact hp

/-- Definite elliptic orbital sum unfolded to an away `κ`-weighted sum times the `GL₂` tree
orbital integral. -/
theorem orbital_def_elliptic_unfold
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat) (v₀ : New.FinPlace F)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (m : ℕ) (hm : quatNeatDepth v₀ ≤ m)
    (K' K₀ : Subgroup D_inf.QuatAdelic)
    (_hK'_open : IsOpen (K' : Set D_inf.QuatAdelic)) (_hK'_cpt : IsCompact (K' : Set D_inf.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (f_v₀ : GL (Fin 2) (New.LocField v₀) → ℂ)
    (hf_supp : ∀ g, f_v₀ g ≠ 0 → g ∈ New.localIntGL (Fin 2) v₀)
    (hf_biinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      f_v₀ (u * g) = f_v₀ g ∧ f_v₀ (g * u) = f_v₀ g)
    (hf_conj : ∀ k ∈ New.localIntGL (Fin 2) v₀, ∀ g, f_v₀ (k⁻¹ * g * k) = f_v₀ g)
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ)
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits) (hell : IsEllipticAtPlace D_inf v₀ δ) :
    ∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ),
        ((quatEllStabCard D_inf K₀ δ q.out : ℂ)⁻¹) *
          defTestFn D_inf v₀ (φ_inf v₀) φ_away f_v₀ (q.out⁻¹ * D_inf.diagEmb δ * q.out) =
      (Nat.card (New.localIntGL (Fin 2) v₀ ⧸
          (New.localCongruence (Fin 2) v₀ m).subgroupOf (New.localIntGL (Fin 2) v₀)) : ℂ) *
        (∑' p₁ : Quotient (sjlDoubleCoset (awayEmb D_inf v₀) (K_away_inf D_inf v₀ K₀)
            (elemCentralizer δ)),
          φ_away (p₁.out⁻¹ * awayEmb D_inf v₀ δ * p₁.out) *
            sjlKappa (glCent D_inf v₀ (φ_inf v₀) δ)
              (Subgroup.center (GL (Fin 2) (New.LocField v₀))) (New.localIntGL (Fin 2) v₀)
              (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
                (sjlStab (awayEmb D_inf v₀) (K_away_inf D_inf v₀ K₀) (elemCentralizer δ) p₁.out))
              (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
                (D_inf.centerUnitsIn K₀))) *
        localGL2TreeOrbitalFn v₀ f_v₀ (locEmbGL D_inf v₀ (φ_inf v₀) δ) := by
  let _ := finite_localIntGL_quot_localCongruence v₀ m
  obtain ⟨hsum, hφ₁_T, hφ₁_K, hφ₂_T, hφ₂_K, hsupp⟩ := def_orbital_rew_setup D_inf hdef v₀ φ_inf m hm
    K' K₀ hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char hmax_v₀ f_v₀ hf_supp hf_biinv hf_conj
    φ_away haway_l haway_r haway_fin (δ := δ)
  have hK_away_open : IsOpen (K_away_inf D_inf v₀ K₀ : Set (quatAwaySubgroup D_inf v₀)) :=
    hK₀_open.preimage continuous_subtypeVal
  have htd := locEmbGL_trace_det D_inf v₀ (φ_inf v₀) δ
  have hell_γ : ∀ r₁ r₂ : New.LocField v₀,
      ¬ (Matrix.trace (locEmbGL D_inf v₀ (φ_inf v₀) δ).val = r₁ + r₂ ∧
        ((locEmbGL D_inf v₀ (φ_inf v₀) δ).det : New.LocField v₀) = r₁ * r₂) :=
    fun r₁ r₂ ⟨ht, hd⟩ ↦ hell r₁ r₂ ⟨htd.1 ▸ ht, htd.2 ▸ hd⟩
  rw [hsum]
  exact unfold_global_to_tree (awayEmb D_inf v₀) (locEmbGL D_inf v₀ (φ_inf v₀))
    (K_away_inf D_inf v₀ K₀) (New.localCongruence (Fin 2) v₀ m) (New.localIntGL (Fin 2) v₀)
    (fun u hu ↦ (New.mem_localCongruence.mp hu).1)
    (elemCentralizer δ) (D_inf.centerUnitsIn K₀)
    (fun z hz ↦ (quat_center_comm D_inf hz.1 δ).symm)
    (fun a ha b hb ↦ congrArg Subtype.val ((elemCentralizerCommGroup hnc).mul_comm ⟨a, ha⟩ ⟨b, hb⟩))
    (def_sjlStab_eq_centerUnitsIn D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hneat hK'_away hK₀_char hmax_v₀ δ)
    (glCent D_inf v₀ (φ_inf v₀) δ)
    (matCentralizerCommGroup (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)).mul_comm
    (fun t ht ↦ Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
      rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ * t = t * δ from ht.symm])
    (fun t _ ht ↦ locEmbGL_injective D_inf v₀ (φ_inf v₀) (ht.trans (map_one _).symm))
    (Subgroup.center _) le_rfl (Subgroup.center_le_centralizer _)
    (fun g₁ : quatAwaySubgroup D_inf v₀ ↦ φ_away (g₁⁻¹ * awayEmb D_inf v₀ δ * g₁)) hφ₁_T hφ₁_K
    (fun g₂ : GL (Fin 2) (New.LocField v₀) ↦ f_v₀ (g₂⁻¹ * locEmbGL D_inf v₀ (φ_inf v₀) δ * g₂))
    hφ₂_T hφ₂_K hsupp
    (fun g₁ g ↦ finGL_LU D_inf v₀ (φ_inf v₀) (K_away_inf D_inf v₀ K₀) hK_away_open hnc hell g₁ g)
    (fun g ↦ finGL_U1 v₀ _ g) (fun g ↦ finGL_U2 v₀ _ g) (fun g ↦ finGL_H v₀ hell_γ g)

/-- **Split vanishing**: the definite orbital sum of `defTestFn φ_away (c_idemp • f_GL2)` vanishes
for noncentral `δ` which is not elliptic at `v₀`. -/
theorem orbital_def_split_vanish
    (D_inf : QuatAlg F) (hdef : D_inf.IsDefiniteQuat)
    (φ_inf : ∀ v : New.FinPlace F,
      D_inf.atFinPlace v ≃ₐ[New.LocField v] Matrix (Fin 2) (Fin 2) (New.LocField v))
    (v₀ : New.FinPlace F) (D_v₀ : QuatAlg F) (𝒪₀ : D_v₀.QuatOrder)
    (ω : (New.LocInt v₀)ˣ →* ℂˣ) (m : ℕ) (c_idemp : ℂ)
    (f_GL2 : GL (Fin 2) (New.LocField v₀) → ℂ) (f_Div : (D_v₀.atFinPlace v₀)ˣ → ℂ)
    (hpair : IsLocalSupercuspidalPair D_v₀ 𝒪₀ v₀ ω m c_idemp f_GL2 f_Div)
    (hm : quatNeatDepth v₀ ≤ m)
    (K' K₀ : Subgroup D_inf.QuatAdelic)
    (_hK'_open : IsOpen (K' : Set D_inf.QuatAdelic)) (_hK'_cpt : IsCompact (K' : Set D_inf.QuatAdelic))
    (hK₀_open : IsOpen (K₀ : Set D_inf.QuatAdelic)) (hK₀_cpt : IsCompact (K₀ : Set D_inf.QuatAdelic))
    (hK₀_le : K₀ ≤ K') (hneat : ∀ g : D_inf.QuatAdelic, D_inf.cosetStab K₀ g ≤ D_inf.centerUnits)
    (hK'_away : ∀ u_k ∈ K', D_inf.evalAt v₀ u_k = 1 → u_k ∈ K₀)
    (hK₀_char : ∀ u_k ∈ K', u_k ∈ K₀ ↔
      Units.map (φ_inf v₀).toMonoidHom (D_inf.evalAt v₀ u_k) ∈ New.localCongruence (Fin 2) v₀ m)
    (hmax_v₀ : IsMaximalCompactAt D_inf K' v₀ (φ_inf v₀))
    (φ_away : quatAwaySubgroup D_inf v₀ → ℂ)
    (haway_l : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (u * x) = φ_away x)
    (haway_r : ∀ u ∈ K_away_inf D_inf v₀ K₀, ∀ x, φ_away (x * u) = φ_away x)
    (haway_fin : Set.Finite {q : quatAwaySubgroup D_inf v₀ ⧸ K_away_inf D_inf v₀ K₀ | φ_away q.out ≠ 0})
    {δ : D_inf.Carrierˣ} (hnc : δ ∉ D_inf.centerUnits) (hnell : ¬ IsEllipticAtPlace D_inf v₀ δ) :
    ∑' q : Quotient (quatEllDoubleCosetSetoid D_inf K₀ δ),
        ((quatEllStabCard D_inf K₀ δ q.out : ℂ)⁻¹) *
          defTestFn D_inf v₀ (φ_inf v₀) φ_away (c_idemp • f_GL2)
            (q.out⁻¹ * D_inf.diagEmb δ * q.out) = 0 := by
  let _ := finite_localIntGL_quot_localCongruence v₀ m
  have hf_supp : ∀ g, (c_idemp • f_GL2) g ≠ 0 → g ∈ New.localIntGL (Fin 2) v₀ := fun g hg ↦
    hpair.supp_gl2 g fun h0 ↦ hg (by simp [h0])
  have hf_biinv : ∀ u ∈ New.localCongruence (Fin 2) v₀ m, ∀ g,
      (c_idemp • f_GL2) (u * g) = (c_idemp • f_GL2) g ∧
      (c_idemp • f_GL2) (g * u) = (c_idemp • f_GL2) g := fun u hu g ↦
    ⟨congrArg (c_idemp * ·) (hpair.biinv_gl2 u hu g).1,
     congrArg (c_idemp * ·) (hpair.biinv_gl2 u hu g).2⟩
  have hf_conj : ∀ k ∈ New.localIntGL (Fin 2) v₀, ∀ g,
      (c_idemp • f_GL2) (k⁻¹ * g * k) = (c_idemp • f_GL2) g := fun k hk g ↦
    congrArg (c_idemp * ·) (hpair.conj_gl2 k hk g)
  obtain ⟨hsum, hφ₁_T, hφ₁_K, hφ₂_T, hφ₂_K, hsupp⟩ := def_orbital_rew_setup D_inf hdef v₀ φ_inf m hm
    K' K₀ hK₀_open hK₀_cpt hK₀_le hneat hK'_away hK₀_char hmax_v₀ (c_idemp • f_GL2)
    hf_supp hf_biinv hf_conj φ_away haway_l haway_r haway_fin (δ := δ)
  have hT_comm : ∀ a ∈ elemCentralizer δ, ∀ b ∈ elemCentralizer δ, a * b = b * a := fun a ha b hb ↦
    congrArg Subtype.val ((elemCentralizerCommGroup hnc).mul_comm ⟨a, ha⟩ ⟨b, hb⟩)
  have hZ_stab := def_sjlStab_eq_centerUnitsIn D_inf v₀ (φ_inf v₀) m K' K₀ hK₀_le hneat hK'_away
    hK₀_char hmax_v₀ δ
  obtain ⟨hsupp_fib, hfin_LZ, hglob⟩ := unfold_global_to_local (awayEmb D_inf v₀)
    (locEmbGL D_inf v₀ (φ_inf v₀)) (K_away_inf D_inf v₀ K₀) (New.localCongruence (Fin 2) v₀ m)
    (New.localIntGL (Fin 2) v₀) (fun u hu ↦ (New.mem_localCongruence.mp hu).1)
    (elemCentralizer δ) (D_inf.centerUnitsIn K₀)
    (fun z hz ↦ (quat_center_comm D_inf hz.1 δ).symm) hT_comm hZ_stab
    (glCent D_inf v₀ (φ_inf v₀) δ)
    (fun t ht ↦ Subgroup.mem_centralizer_iff.mpr fun _ hh ↦ by
      rw [Set.mem_singleton_iff.mp hh, ← map_mul, ← map_mul, show δ * t = t * δ from ht.symm])
    (fun t _ ht ↦ locEmbGL_injective D_inf v₀ (φ_inf v₀) (ht.trans (map_one _).symm))
    (fun g₁ : quatAwaySubgroup D_inf v₀ ↦ φ_away (g₁⁻¹ * awayEmb D_inf v₀ δ * g₁)) hφ₁_T hφ₁_K
    (fun g₂ : GL (Fin 2) (New.LocField v₀) ↦ (c_idemp • f_GL2) (g₂⁻¹ * locEmbGL D_inf v₀ (φ_inf v₀) δ * g₂))
    hφ₂_T (fun u hu g ↦ hφ₂_K u (Subgroup.mem_sup_right hu) g) hsupp
  have hK_away_open : IsOpen (K_away_inf D_inf v₀ K₀ : Set (quatAwaySubgroup D_inf v₀)) :=
    hK₀_open.preimage continuous_subtypeVal
  have hsplit_loc : localGL2SplitOrbitalFn v₀ (c_idemp • f_GL2) (locEmbGL D_inf v₀ (φ_inf v₀) δ) = 0 := by
    have hvan : localGL2SplitOrbitalFn v₀ f_GL2 (locEmbGL D_inf v₀ (φ_inf v₀) δ) = 0 := by
      refine hpair.split_vanish (locEmbGL D_inf v₀ (φ_inf v₀) δ) ?_ ?_
      · by_contra hnot
        exact hnell fun r₁ r₂ ⟨ht, hd⟩ ↦ hnot ⟨r₁, r₂, (locEmbGL_trace_det D_inf v₀ (φ_inf v₀) δ).1.trans ht,
          (locEmbGL_trace_det D_inf v₀ (φ_inf v₀) δ).2.trans hd⟩
      · rintro ⟨c, hc⟩
        exact locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc ⟨c.1, by
          rw [hc]
          have h_ext : ((Matrix.GeneralLinearGroup.scalar (Fin 2) c).1) = c.1 • (1 : Matrix (Fin 2) (Fin 2) (New.LocField v₀)) := by
            apply Matrix.ext; intro i j
            by_cases hij : i = j <;> simp [Matrix.GeneralLinearGroup.scalar, Matrix.scalar_apply, hij]
          exact h_ext⟩
    calc localGL2SplitOrbitalFn v₀ (c_idemp • f_GL2) (locEmbGL D_inf v₀ (φ_inf v₀) δ)
        = c_idemp * localGL2SplitOrbitalFn v₀ f_GL2 (locEmbGL D_inf v₀ (φ_inf v₀) δ) := by
          simp only [localGL2SplitOrbitalFn, Pi.smul_apply, smul_eq_mul]
          simp_rw [mul_left_comm _ c_idemp]; exact tsum_mul_left
      _ = 0 := by rw [hvan, mul_zero]
  rw [hsum, hglob]
  refine mul_eq_zero_of_right _ ((tsum_congr fun p₁ ↦ ?_).trans tsum_zero)
  by_cases hp₁ : φ_away (p₁.out⁻¹ * awayEmb D_inf v₀ δ * p₁.out) = 0
  · rw [hp₁, zero_mul]
  · have hZ_L : sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀) ≤
        sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
          (sjlStab (awayEmb D_inf v₀) (K_away_inf D_inf v₀ K₀) (elemCentralizer δ) p₁.out) := by
      rintro x ⟨z, hz, hzx⟩
      have hz1 := (hZ_stab (p₁.out, 1)) ▸ hz
      exact ⟨z, (mem_sjlStab_iff (awayEmb D_inf v₀) (K_away_inf D_inf v₀ K₀) (elemCentralizer δ) p₁.out z).mpr
        ⟨hz1.1, ((mem_sjlStab_iff ((awayEmb D_inf v₀).prod (locEmbGL D_inf v₀ (φ_inf v₀)))
          ((K_away_inf D_inf v₀ K₀).prod (New.localCongruence (Fin 2) v₀ m))
          (elemCentralizer δ) (p₁.out, 1) z).mp hz1).2.1⟩, hzx⟩
    have hZ_K₂ : ∀ g : GL (Fin 2) (New.LocField v₀),
        sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
          (D_inf.centerUnitsIn K₀) ≤
          (New.localIntGL (Fin 2) v₀ |>.map (MulAut.conj g).toMonoidHom).comap
            (glCent D_inf v₀ (φ_inf v₀) δ).subtype := by
      intro g x ⟨z, hz, hzx⟩
      have hzg := (hZ_stab (1, g)) ▸ hz
      have hzJ := ((mem_sjlStab_iff ((awayEmb D_inf v₀).prod (locEmbGL D_inf v₀ (φ_inf v₀)))
        ((K_away_inf D_inf v₀ K₀).prod (New.localCongruence (Fin 2) v₀ m))
        (elemCentralizer δ) (1, g) z).mp hzg).2.2
      change x.1 ∈ (New.localIntGL (Fin 2) v₀).map (MulAut.conj g).toMonoidHom
      refine ⟨g⁻¹ * locEmbGL D_inf v₀ (φ_inf v₀) z * g, (New.mem_localCongruence.mp hzJ).1, ?_⟩
      change g * (g⁻¹ * locEmbGL D_inf v₀ (φ_inf v₀) z * g) * g⁻¹ = x.1
      rw [show locEmbGL D_inf v₀ (φ_inf v₀) z = x.1 from hzx]; group
    have hfib := unfold_local_fiber_split (glCent D_inf v₀ (φ_inf v₀) δ)
      (matCentralizerCommGroup (locEmbGL_not_scalar D_inf v₀ (φ_inf v₀) hnc)).mul_comm
      (Subgroup.center _) (New.localIntGL (Fin 2) v₀) le_rfl (Subgroup.center_le_centralizer _)
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (sjlStab (awayEmb D_inf v₀) (K_away_inf D_inf v₀ K₀) (elemCentralizer δ) p₁.out))
      (sjlLocImage (locEmbGL D_inf v₀ (φ_inf v₀)) (glCent D_inf v₀ (φ_inf v₀) δ)
        (D_inf.centerUnitsIn K₀))
      hZ_L hZ_K₂
      (fun g ↦ finGL_LU_split D_inf hdef v₀ (φ_inf v₀) (K_away_inf D_inf v₀ K₀) hK_away_open hnc hnell p₁.out g)
      (hfin_LZ p₁.out) (fun g ↦ finGL_U1 v₀ _ g) (fun g ↦ finGL_U2 v₀ _ g)
      (fun g₂ : GL (Fin 2) (New.LocField v₀) ↦ (c_idemp • f_GL2) (g₂⁻¹ * locEmbGL D_inf v₀ (φ_inf v₀) δ * g₂))
      hφ₂_T hφ₂_K (hsupp_fib p₁ hp₁)
    rw [hfib]
    change _ * (_ * localGL2SplitOrbitalFn v₀ (c_idemp • f_GL2) (locEmbGL D_inf v₀ (φ_inf v₀) δ)) = 0
    rw [hsplit_loc, mul_zero, mul_zero]
