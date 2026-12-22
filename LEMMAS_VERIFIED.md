# `LEMMAS_VERIFIED.md` — سجل الليّمات الموثّقة والعوائق المرفوضة (`p-vs-np-yates-lean4`)

**التصريح الصريح:** لم أثبت المسألة (P مقابل NP لا تزال مفتوحة).  
**آخر تحديث:** `2026-12-21T21:24+03:00` (الجولة 12)  
**مرجع CI على GitHub:** مستودع `Musab-Banat/p-vs-np-yates-lean4` — الفرع `main` — التشغيل `#4` (`sha=f4430a6d30ef7b14c75b493cbeca7f23f55d5483`، الحالة: **`success`** على Lean `4.36.0` عبر `.github/workflows/lean-ci.yml`).

## 1. وحدات Lean 4.36.0 المصرَّفة والمؤكَّدة في CI (`main`)

تُختبَر الملفات التالية آلياً في GitHub Actions مع فحص صارم يمنع `sorryAx` و`ofReduceBool` و`trustCompiler` (المسلمات القياسية فقط `{propext, Classical.choice, Quot.sound}`):

| الملف | الحالة | الملاحظات والاعتمادات |
| --- | :---: | --- |
| `lean/YatesBoundsRound7.lean` | **CI `success`** (`#4`) | أُصلحت `omega` على تعريفات غير شفافة (`rfl`) في التشغيل `#2/#3`. |
| `lean/YatesMAJ4Round8.lean` | **CI `success`** (`#4`) | حدود وتقديرات `MAJ_4` الحسابية؛ نواة Lean 4.36.0 خالصة دون Mathlib. |
| `lean/YatesSpaceFMMRound9.lean` | **CI `success`** (`#4`) | أُصلح `def ratLt/ratLe` إلى `abbrev ratLt/ratLe` لتصريف `Decidable` في التشغيل `#3` (`45087577dd`). |
| `lean/YatesExactSharpSAT.lean` | موجود على `main` | نواة Yates Split-and-List؛ غير مدرج حالياً في حلقة `lean-ci.yml`. |
| `lean/Phase2_TMRunner.lean` | موجود على `main` | نموذج آلة تورنغ؛ غير مدرج حالياً في حلقة `lean-ci.yml`. |
| `lean/PvsNPPhase1.lean` | موجود على `main` | الأساسيات الأولية؛ غير مدرج حالياً في حلقة `lean-ci.yml`. |

## 2. وحدات محلية مصلَّحة لكنها غير مرفوعة بعد (`UNCOMPILED`)

| الملف | الحالة | الإصلاح المنجَز في الجولة 12 |
| --- | :---: | --- |
| `YatesMAJ5Round10.lean` | **`UNCOMPILED`** (محلي) | استُبدل `def ratLt/ratLe` بـ `abbrev ratLt/ratLe` (الأسطر 25 و29) لمنع فشل `Decidable` عند الرفع إلى Lean 4.36.0 CI. |
| `YatesMcDiarmidRound11.lean` | **`UNCOMPILED`** (محلي) | استُبدل `def ratLt/ratLe` بـ `abbrev ratLt/ratLe` (الأسطر 34 و38) لمنع فشل `Decidable` عند الرفع إلى Lean 4.36.0 CI. |

## 3. ليّمات الجولة 12 المتحقَّق منها حسابياً (جاهزة للعزل الشكلي في Lean 4.36.0)

| المعرّف | الاسم والتوقيع الرياضي | الاعتماد / التحقق | حالة Lean/CI |
| --- | --- | --- | :---: |
| `L12-01` | **تمثيل البيان البسيط لدوائر القراءة 2 وتداخل 1:** كل دائرة $\mathrm{THR}\circ\mathrm{THR}$ بقراءة $r=2$ وتداخل $\le 1$ تكافئ بياناً بسيطاً $G=(V,E)$ مغلقاً تحت التثبيت الجزئي. | برهان تركيبي مباشر | غير مصوَّغ بعد |
| `L12-02` | **اختزال `#EdgeCover` (اكتمال `#P`):** لدوائر $\mathrm{THR}\circ\mathrm{THR}$ الرتيبة غير الموزونة بقراءة $r=2$ وتداخل 1، يحسب التوقع الدقيق $2^{-|E|}\#\mathrm{EdgeCover}(G)$. | Python دقيق: `P_4=2/8, C_4=7/16, C_5=11/32, K_4=41/64, K_{3,3}=265/512` | غير مصوَّغ بعد |
| `L12-03` | **حدّ قابلية المعالجة للشجر وعرض الشجرة المحدود:** حساب التوزيع الدقيق لـ $S$ يتم بزمن كثير الحدود حتمي على الغابات (مثل $P_m$ بزمن $O(m^2)$). | Python DP مطابق للقوة الغاشمة: `P_4=2/8, P_6=5/32, P_8=13/128` | غير مصوَّغ بعد |
| `L12-04` | **العزوم الثابتة من الرتبة $k$:** تُحسب $\mathbb{E}[\prod_{r=1}^k g_{j_r}]$ حتمياً بزمن كثير الحدود لكل ثابت $k$ (تعداد $2^{\binom{k}{2}}$ حافة مستحثة). | تحليل Holant / بياني | غير مصوَّغ بعد |
| `L12-05` | **الأرضية التباينية لفورييه في البيان البسيط للقراءة 2:** إذا كان التداخل $\le 1$ وكانت البوابات $\mathrm{MAJ}_{d_j}$ فردية، فإن $\mathrm{Var}(S)\ge \sum_j w_j^2(\mathrm{Var}(g_j)-W_1(g_j))\ge (1-2/\pi)\|w\|_2^2$ مقارِباً، وهي محكمة على $K_{t,t}$ ($S_-$) و$K_m$ الموجه ($S_+$). | Python دقيق: `t=101 -> Var(S_-)/m = 0.360221`, `m=102 -> 0.360221` | غير مصوَّغ بعد |
| `L12-06` | **تلاشي التراكم الثالث بالتناظر الفردي:** لكل دائرة قراءة 2 ببوابات فردية التناظر، $S(-x)=-S(x)$ لذا $\mathbb{E}[S]=0$ و$\kappa_3(S)=0$ مطابَقةً. | برهان جبري مباشر | غير مصوَّغ بعد |
| `L12-07` | **التقسيم المسبق غير المتماثل مع حذف البوابات الثلاثية (`r=2`):** عند `(d, d, d+f)` مع `3d+f=1` و$\omega=2.371552$: `(m=3, M4)` تعطي $\delta=0.817633, S=0.580372$؛ `(m=4, M3)` تعطي $\delta=0.832260, S=0.533822$؛ `(m=5, M3)` تعطي $\delta=0.836335, S=0.520855$. | Python `scipy.optimize.brentq` | غير مصوَّغ بعد |

## 4. العوائق والمسارات المرفوضة (`[OBSTRUCTION]` — لا تُكرَّر)

- `[OBSTRUCTION] Asymmetric 3-split FMM (pure):` لا يمكن لأي تقسيم $(a,b,c)$ مع $a+b+c=1$ كسر $\omega/3 \approx 0.790517$ (ولا بلوغ $5/9$) بسبب التناظر وتحت-الجمع لـ $\omega(a,b,c) \ge \omega/3$.
- `[OBSTRUCTION] M2 symmetric proportional fixing (r=2, m=3,4,5):` يعطي $\delta = 0.821552 / 0.837069 / 0.842241$ وهو أضعف صراحةً من التقسيم المسبق غير المتماثل `(d,d,d+f)`.
- `[OBSTRUCTION] M4 fix-all-V3-in-3-crossing (r=2, m=4,5):` يفرط في التثبيت ويعطي $\delta = 0.841338$ ($m=4$) و$0.859814$ ($m=5$)، أضعف من M2 وM3.
- `[OBSTRUCTION] Exact poly-time conditional expectations on general read-2 overlap-1 THR∘THR:` مستحيل ما لم يكن $\mathrm{P}=\#\mathrm{P}$ بسبب اختزال `#EdgeCover` (`L12-02`).
- `[OBSTRUCTION] Independent-gate Poisson-binomial DP & pairwise-moment Gaussian closure:` يفشلان بوضوح؛ على $K_4$ ($\mathrm{MAJ}_3$) التوزيع ثنائي المنوال `{0:5/32, 1:1/4, 2:3/16, 3:1/4, 4:5/32}` و$\kappa_4=-3/256\neq 0$.
- `[OBSTRUCTION] Linear expectation proxy E[S|X_e=b] for Pr[S>=T|X_e=b]:` ينعكس مع الإشارات السالبة على مسار من 3 رؤوس (`x_0=0: E=2.1250, P=0.9688` مقابل `x_0=1: E=2.0000, P=1.0000`).
- `[OBSTRUCTION] Universal poly^-1(n) variance floor for weighted balanced multigraph read-2:` دُحض بمثال الأوزان المتزايدة أسيّاً $W(x)=\sum_{i=0}^{k-1}2^i x_i$ حيث $\mathrm{Var}(g_1)=1-2^{-(2k+2)}\to 1$ لكن $\mathrm{Var}(S)=2^{1-k}$ والتفرطح الزائد $\gamma_2(S)=2^{k+1}-3$ ينفجر أسيّاً.
- `[OBSTRUCTION] Fourier root-of-unity inversion for exact CAPP:` يختزل إلى $m+1$ تقييمات لنفس دالة التقسيم البيانية غير القابلة للتفكيك $G_S(\omega^\ell)$ دون تسريع.

## 5. إضافات الجولة الثالثة عشرة (`2026-12-21T22:10+03:00`)

| المعرّف | الاسم والتوقيع الرياضي | الاعتماد / التحقق | حالة Lean/CI |
| --- | --- | --- | :---: |
| `L13-01` | **إغلاق فجوة `AND ∘ MAJ` النقية (اختزال `#Matchings`):** لكل بيان بسيط 3-منتظم $G=(V,E)$، الدائرة الرتيبة غير الموزونة الصارمة القراءة 2 وتداخل 1 (`d_j=3, T_j=2`، دون بتات ثابتة أو نفي أو بتات خاصة) تحقق $\#(\mathrm{AND}\circ\mathrm{MAJ})(C_G)=\#\mathrm{Matchings}(G)$، لذا هي **`#P`-صعبة**. | Vadhan (2001) + Python: `K_4=10, K_{3,3}=34, Y_3=32` | غير مصوَّغ بعد |
| `L13-02` | **اختزال `#Matchings` إلى `MAJ ∘ MAJ` النقية عبر حشو $K_2$:** باستغلال التناظر الذاتي للبوابات الفردية ($N_s=N_{2k-s}$)، يعطي إلحاق $r\in\{0,\dots,k\}$ نسخ منفصلة من $K_2$ نظاماً مثلثياً سفلياً بمحدد **$\det(M_k)=1$ مطابَقةً لجميع $k\ge 1$** لكلا العتبتين العلييين (الضعيفة والصارمة). | Python دقيق: `EXACT_MATCH=True` على `K_4, K_{3,3}, Y_3, K_6` | غير مصوَّغ بعد |
| `L13-03` | **فترة دوبروشين المغلقة للـ `MAJ_Δ` النقية ($b=0$):** للعامل $f_{j,\lambda}(s)=1+(\lambda-1)\mathbf{1}[s\ge t]$، يتحقق شرط وحدانية دوبروشين $\alpha_D(\lambda)<1$ **إذا وفقط إذا** $\lambda\in(\frac{\Delta-2}{\Delta},\frac{\Delta}{\Delta-2})$. | Python دقيق: $\Delta=3:(1/3,3)$, $\Delta=4:(1/2,2)$, $\Delta=5:(3/5,5/3)$, $\Delta=7:(5/7,7/5)$ | غير مصوَّغ بعد |
| `L13-04` | **وحدانية دوبروشين القوية عند $(d=7,\Delta=3,b=4)$:** متجه $p=[1/16,5/16,11/16,15/16]$ يحقق $\alpha_D=21/43=0.488372<1$ و$\alpha_{\mathrm{arb}}=0.809643<1$ و$\alpha_D(\lambda)<1$ لجميع $\lambda\in[0,\infty)$. | Python كسري دقيق | غير مصوَّغ بعد |
| `L13-05` | **وحدانية دوبروشين المتجانسة عند $(d=5,\Delta=3,b=2)$:** متجه $p=[0,1/4,3/4,1]$ يحقق $\alpha_D=4/5=0.8<1$ لجميع $\lambda\in[0,\infty)$ (لكنها تنكسر مع الجيران غير المشروطة `(p,1)` عند `1.000`). | Python كسري دقيق | غير مصوَّغ بعد |

### عوائق جديدة مرفوضة في الجولة 13 (`[OBSTRUCTION]`)

- `[OBSTRUCTION] Pure zero-private-bit (b=0) MAJ_Δ Dobrushin uniqueness (Δ ≥ 3):` تفشل لجميع $\Delta \ge 3$ لأن $R_{e,e'} = 1/2$ و$\alpha_D = \Delta - 1 \ge 2 > 1$.
- `[OBSTRUCTION] Antiferromagnetic coupling blocks ferromagnetic FKG / Jerrum–Sinclair:` التقعّر اللوغاريتمي لـ $p_j(s)$ ($\Delta\ell(s)\le 0$) يجعل التفاعل تنافرياً (مضاداً للمغناطيسية الحديدية).
- `[OBSTRUCTION] Soft-limit jump in f_{j,λ} when b ≤ t-2:` عند $p(0)=p(1)=0$، تقفز $\alpha_D(\lambda)$ إلى $3$ ($d=5,\Delta=4,b=1$, كسر عند $\lambda=3$) وإلى $4$ ($d=7,\Delta=5,b=2$, كسر عند $\lambda=11/3$).
- `[OBSTRUCTION] Odd-degree self-duality on odd m:` يفرض $E[C(X)]=1/2$ مطابَقةً لجميع $m$ الفردية مع بوابات فردية.
- `[OBSTRUCTION] Private (read-1) bits cannot simulate constant-bit padding deterministically:` إلحاق $p\ge 1$ بتات خاصة ينتج أوزاناً كسرية دائماً (مثل $[0,1/2,1,1]$ عند $d=3,p=1$).
- `[OBSTRUCTION] Direct #EdgeCover from odd-degree vertices (p=0):` البوابات الفردية ($d=3,T=2$ و$d=5,T=3$) ترمّز قيود مكملات $b$-المطابقة لا `#EdgeCover`.

## 6. إضافات الجولة الرابعة عشرة (`2026-12-21T23:44+03:00`)

| المعرّف | الاسم والتوقيع الرياضي | الاعتماد / التحقق | حالة Lean/CI |
| --- | --- | --- | :---: |
| `L14-01` | **انهيار $K_4$ مقياس `5` (`K4_MOD5_COLLAPSE`):** $P_{K_4}(z)=10+16z+12z^2+16z^3+10z^4\equiv z(1+z)^2\pmod 5$، لذا $C_k^{(K_4)}[r,s]=[z^{2r+s}]P_{K_4}(z)^r\equiv \binom{2r}{r+s}\pmod 5$ مثلثية سفلية بواحدات على القطر، ومنه **$\det(M_k^{(K_4)})=\det(C_k^{(K_4)})\equiv 1\pmod 5\neq 0$ لجميع $k\ge 0$**. | برهان جبري من 3 أسطر + Python دقيق لـ $k=1..15$ (`det mod 5 = 1`) | غير مصوَّغ بعد |
| `L14-02` | **اكتمال `#P` للـ `MAJ ∘ MAJ` النقية الصارمة 3-منتظمة (`STRICT_3REG_PURE_MAJ_MAJ_SHARPP_COMPLETE`):** حشو $G_0\sqcup r K_4$ ($r=0..t_0$) + `L14-01` + $c_0(G_0)=\#\mathrm{Matchings}(G_0)$ + Vadhan (2001) يغلق الحالة الصارمة دون بوابات $d_j=1$ أو بتات خاصة أو ثوابت أو نفي (ويحفظ التسطيح لأن $K_4$ مسطح). | Python مطابق تماماً على $K_{3,3}$ | غير مصوَّغ بعد |
| `L14-03` | **أصفار $Z_G(\lambda)$ ونصف قطر الخلوّ $r^*=\min|\lambda-1|$ على 5 بيانات 3-منتظمة ($K_4, Y_3, K_{3,3}, Q_3$, Petersen):** جميعها $r^*>1$: $(d=7,b=4): r^*\ge 1.524546$ ($Y_\infty: r_c\approx 1.509120$)؛ $(d=5,b=2): r^*\ge 1.386931$ ($Y_\infty: r_c\approx 1.368667$)؛ $(d=3,b=0): r^*\ge 1.108288$ ($Y_\infty: r_c\approx 1.086568$). | Python `numpy/sympy/mpmath` (50 خانة) + مصفوفة انتقال $4\times 4$ | غير مصوَّغ بعد |

### عوائق جديدة مرفوضة في الجولة 14 (`[OBSTRUCTION]`)

- `[OBSTRUCTION] No universal Lee–Yang unit-circle property:` يسقط Lee–Yang على `Q_3` في $(d=5,\Delta=3,b=2)$ ($|\lambda|=0.971504, 1.029332$) وعلى $K_{3,3}, Q_3$, Petersen في $(d=3,\Delta=3,b=0)$.
- `[OBSTRUCTION] Shrinking finite-graph r*(G):` يتناقص $r^*(G)$ رتيباً مع $|V|$ ($K_4 > Y_3 > K_{3,3} > Q_3 > \text{Petersen}$ و$Y_3 > Y_4 > Y_5 > Y_6 > Y_8$)، لذا الاختبار المنتهي يعطي حداً أعلى فقط على نصف القطر الكوني.
- `[OBSTRUCTION] No simple Vandermonde/power-of-2 factorization for det(M_k^{(K_4)}):` يحتوي الجزء الفردي على أعداد أولية كبيرة غير منتظمة (`61, 191, 80989, 1202279569`)؛ الإغلاق النظيف يتم عبر `mod 5`.
- `[OBSTRUCTION] No mod-p deg-1 collapse for Prism, K_{3,3}, or Q_3:` بين الأدوات الأربع، وحده $K_4$ ينهار إلى درجة فعالة 1 مقياس عدد أولي ($p=5$).


## 7. إضافات الجولة الخامسة عشرة (`2026-12-22T00:47+03:00`)

### أ. وحدة Lean 4.36.0 الجديدة (`UNCOMPILED` — فحص ساكن نظيف)

| الملف | الحالة | التدقيق الساكن |
| --- | :---: | --- |
| `YatesK4Mod5Round15.lean` | **`UNCOMPILED`** (محلي) | 110 أسطر، 12 مبرهنة/ليّما، 5 أسطر `#print axioms`؛ **0** مواضع فعلية لـ `sorry`/`sorryAx`/`axiom`/`native_decide`/`ofReduceBool`/`trustCompiler`/`admit` في الشفرة (التكرار في السطر 3 تعليق ترويسة فقط). يُصوّغ `pK4_mod5_eq_target`، `choose_upper_zero`، `choose_diag_one`، `C4_mod5_matches_choose`، و`det_unit_lt_mod5`. |

### ب. الليّمات الجديدة المتحقَّق منها (`K_{3,3}` ثنائية التجزئة)

| المعرّف | الاسم والتوقيع الرياضي | الاعتماد / التحقق | حالة Lean/CI |
| --- | --- | --- | :---: |
| `L15-01` | **التحليل التام لـ $K_{3,3}$ مقياس `5` (`K33_MOD5_COLLAPSE`):** لـ $f(z)=\frac{1}{2}z^{-3}P_{K_{3,3}}(z)\equiv 1+2g(z)\pmod 5$ حيث $g(z)=z^3-z-z^{-1}+z^{-3}$، يتحول أساس الصفوف $\{g^r\}$ بتحويل مثلثي سفلي بواحدات إلى أساس مجاميع القوى $\{u_r(g)\}$ المولَّد بـ $-\log((1+t^2)^2-gt)$. | Python/SymPy دقيق: مطابقة $A(t,z)A(t,z^{-1})=(1+t^2)^2-g(z)t$ صفرية رمزياً | غير مصوَّغ بعد |
| `L15-02` | **عدم انعدام محدد $C_k^{(K_{3,3})}$ مقياس `5` لجميع $k\ge 0$:** عبر $A(t,z)=1+zt+z^2t^2-z^3t$، المصفوفة $U_k$ مثلثية علوية على $\mathbb{Z}$ بقطر $d_r=2$ إذا $3\mid r$ و$-1$ إذا $3\nmid r$، ومنه $\det(G_k)=2^{\lfloor k/3\rfloor}(-1)^{k-\lfloor k/3\rfloor}$ و$\det(\widehat{C}_k^{(K_{3,3})})\equiv 2^{k(k+1)/2+\lfloor k/3\rfloor}(-1)^{k-\lfloor k/3\rfloor}\not\equiv 0\pmod 5$. | Python دقيق: مطابقة كاملة لـ $k=0..29$ وقطر LU لـ $r=1..150$ و`det(G_k)` على $\mathbb{Z}$ لـ $k=0..12$ | غير مصوَّغ بعد |
| `L15-03` | **استرداد $P_H(z)$ وحساب $\#\mathrm{Matchings}(H)$ على بيانات 3-منتظمة ثنائية التجزئة:** الحشو $H\sqcup K_{3,3}^{\sqcup r}$ ($0\le r\le k$) يسترد جميع معاملات $P_H(z)$ بزمن $\mathrm{poly}(k)$ بحل $C_k^{(K_{3,3})}\mathbf{c}=\mathbf{M}$ (تنبيه مرجعي: يُستكمل توثيق المرجع الأولي لاكتمال `#Matchings` = `Holant([1,1,0,0])` على البيانات **البسيطة** 3-منتظمة ثنائية التجزئة قبل صياغة المبرهنة النهائية). | برهان اختزال كامل | غير مصوَّغ بعد |

### عوائق جديدة مرفوضة في الجولة 15 (`[OBSTRUCTION]`)

- `[OBSTRUCTION] No mod-p deg-1 collapse for simple bipartite 3-regular gadgets:` لم يُظهر أي من $K_{3,3}, Q_3, 10\mathrm{A}/10\mathrm{B}, \mathrm{Prism}(C_6)$, Heawood, Möbius–Kantor, $\mathrm{Prism}(C_8)$, أو Pappus انهياراً لـ $Q_G(x)/g$ إلى درجة فعالة 1 مقياس أي عدد أولي.
- `[OBSTRUCTION] Mod-2 pure monomial collapse x^d fails direct triangularity:` لأن $[z^0](z+z^{-1})^{2n}=\binom{2n}{n}\equiv 0\pmod 2$ لكل $n\ge 1$، كما فشل دمج $K_{3,3}$ و$Q_3$ مقياس 2 في بلوغ الرتبة الكاملة على الأعمدة $1..k$ لـ $2\le k\le 24$.
- `[OBSTRUCTION] Dagum–Luby (1992) cannot be cited directly for c_0:` المعامل $c_0=[z^0]P_H(z)$ يعدّ جميع المطابقات (`#Matchings`, $\deg_S(v)\le 1$) لا المطابقات المثالية فقط (`#PerfectMatchings`, $\deg_S(v)=1$).
- `[OBSTRUCTION] Exact deg-1 Q_{θ_3}(x)/4=x and Q_{C_4+2dbl}(x)/4≡2x (mod 3):` تصح للبيانات المتعددة (multigraphs) فقط لا البيانات البسيطة.


## 8. إضافات الجولة السادسة عشرة (`2026-12-22T01:52+03:00`)

### أ. وحدة Lean 4.36.0 الجديدة (`UNCOMPILED` — فحص ساكن نظيف)

| الملف | الحالة | التدقيق الساكن |
| --- | :---: | --- |
| `YatesK33Mod5Round16.lean` | **`UNCOMPILED`** (محلي) | 100 سطر، 18 مبرهنة، 12 سطر `#print axioms`، **0** مواضع فعلية لأي كلمة محظورة. يوثّق `pK33_sum_eq_512`، `fK33_mod5_eq_target`، `detGMod5_nonzero`، `detCHatMod5_nonzero` لجميع `k : Nat`، وفحوصات `k=1..8` المطابقة لـ SymPy. |

### ب. تدقيق ملفات Lean الستة على GitHub `main` (`Musab-Banat/p-vs-np-yates-lean4`)

| المعرّف | النتيجة | حالة Lean/CI |
| --- | --- | :---: |
| `L16-01` | **تدقيق كامل لجميع الملفات الستة على `main` (`0` كلمات محظورة في الشفرة):** `YatesBoundsRound7` (268 سطراً، 44/44 `#print axioms`)، `YatesMAJ4Round8` (259 سطراً، **35/45 — ينقص 10**)، `YatesSpaceFMMRound9` (274 سطراً، 67/67)، `YatesExactSharpSAT` (202 سطر، 7/8 — ينقص `add_two_le_three_pow`، خارج CI)، `Phase2_TMRunner` (155 سطراً، 0/6، خارج CI)، `PvsNPPhase1` (214 سطراً، 0/10، خارج CI). | **CI `success`** (`#4` للملفات الثلاثة الأساسية) |
| `L16-02` | **ملاحظات صيانة وتوثيق مكتشفة في `main`:** (1) ترويسة `STATUS: UNCOMPILED` قديمة في `YatesBoundsRound7` و`YatesMAJ4Round8` و`YatesSpaceFMMRound9` رغم نجاح CI؛ (2) تعليق `PvsNPPhase1.lean` (الأسطر 68–69) يدّعي تطبيق `TM2` و`TimeModel` في `Phase2_TMRunner` بينما الأخير نظام انتقالات مجرد؛ (3) `maj4Plus_universal_bounds` و`maj4Zero_universal_bounds` غير مقيّدتين بـ `0 ≤ k`؛ (4) `ratLt`/`ratLe` تفترضان مقامات موجبة دون تقييد. | موثَّق للتصحيح |
| `L16-03` | **تدقيق مرجعي صارم لـ `#Matchings` على البيانات البسيطة 3-منتظمة ثنائية التجزئة:** لا يصرّح أي مصدر أولي مُتحقَّق منه (`Dagum–Luby 1992`, `Vadhan 2001`, `Xia–Zhang–Zhao 2007`, `Cai–Huang–Lu 2012`, `Cai–Lu–Xia 2011/12`, `Fan–Cai 2020/23`, `Cai–Fan–Liu 2021/23`) باكتمال `#P` لـ `#Matchings` (`Holant([1,1,0,0]|[1,1,0,0])`) تحديداً على البيانات **البسيطة** 3-منتظمة ثنائية التجزئة. الثابت بيقين: `Dagum–Luby 1992 (Thm. 6.2)` يثبت `#PerfectMatchings` على البسيطة 3-منتظمة ثنائية التجزئة، و`Cai–Huang–Lu 2012 (Lem. 1, Thm. 3)` يثبت `#Matchings` على البيانات العامة (غير ثنائية التجزئة) 3-منتظمة متعددة الحواف. | **فجوة نطاق موثَّقة بصدق** |

### عوائق وتنقيحات جديدة في الجولة 16 (`[OBSTRUCTION]`)

- `[OBSTRUCTION] Do NOT cite Holant([1,1,0,0]|[1,1,0,0]) #P-completeness on SIMPLE 3-regular bipartite graphs as already covered by Dagum–Luby 1992 or Cai–Huang–Lu 2012:` يلزم اختزال مباشر خالٍ من الحواف المتوازية من `#PerfectMatchings` (Dagum–Luby 1992, Thm. 6.2) إلى `#Matchings` على بيانات بسيطة 3-منتظمة ثنائية التجزئة (أولوية الجولة 17).
- `[OBSTRUCTION] PvsNPPhase1.lean L68-69 claim that Phase2_TMRunner instantiates Mathlib.Computability.TM2 and TimeModel:` غير دقيق في الشفرة الحالية ويجب تصحيحه في التوثيق.


## 9. إضافات الجولة السابعة عشرة (`2026-12-22T02:16+03:00`)

### إغلاق فجوة اكتمال `#P` للـ `MAJ ∘ MAJ` النقية البسيطة الصارمة 3-منتظمة وثنائية التجزئة بالكامل

| المعرّف | الاسم والتوقيع الرياضي | الاعتماد / التحقق | حالة Lean/CI |
| --- | --- | --- | :---: |
| `L17-01` | **أداة الحافة ثنائية المعلمتين `J_{p,q} = J_1^p — J_2^q — J_1^p`:** مع $J_1 = K_{3,3}-e$ ($M_1=\begin{pmatrix}27&13\\13&7\end{pmatrix}$, $\det=20$) و$J_2 = Q_3-e$ ($M_2=\begin{pmatrix}86&42\\42&22\end{pmatrix}$, $\det=128$) غير التبديليتَين ($[M_1,M_2]=\begin{pmatrix}0&8\\-8&0\end{pmatrix}$)، يبقى كل بيان استعلام $H_{p,q}$ بسيطاً وثنائي التجزئة وصارماً 3-منتظم بحجم $|V|=n(2+36p+24q)$. | Python دقيق: $M(J_1\text{—}J_2)=M_1M_2$ و`H_{1,1}(K_{3,3})` (`|V|=186, |E|=279`) | غير مصوَّغ بعد |
| `L17-02` | **الاستيفاء الكسري الدقيق على $\mathbb{Q}$ (`O(n^2)` استعلام):** عبر معلمة Cayley–Hamilton $M(s,w)=(sI+M_1)(wI+M_2)(sI+M_1)$ وعُقد متمايزة تماماً $s_1>\dots>s_{6n+1}$ و$w_1>\dots>w_{3n+1}$ ($\det(V_s\otimes V_w)\neq 0$)، يسترد المنحنى الكسري $w(s)=-\frac{21s^2+1416s+23612}{13(s+17)}$ مصفوفة قطرية $a(s,w(s))\mathrm{diag}(1,t(s))$ ومنها كامل متعددة حدود المطابقات `P_G^{match}(t)` عند $s=0..n$. | Python `Fraction`: تطابق تام على `K_{3,3}` (`#PM=6`)، `Q_3` (`#PM=9`)، و`Prism(C_6)` (`#PM=20`) | غير مصوَّغ بعد |
| `L17-03` | **المبرهنة المغلقة (`SIMPLE_BIP_3REG_PURE_MAJ_MAJ_SHARPP_COMPLETE`):** بدمج `Dagum–Luby (1992, Thm. 6.2)` + `L17-01`/`L17-02` (اختزال `#PM` إلى `#Matchings` على بيانات بسيطة 3-منتظمة ثنائية التجزئة) + `L15-01`–`L15-03` (حشو $K_{3,3}$ مقياس `5`)، يصبح العدّ الدقيق لـ **`MAJ ∘ MAJ` النقية الرتيبة غير الموزونة بقراءة `2` وتداخل `1` على البيانات البسيطة الصارمة 3-منتظمة وثنائية التجزئة `#P`-كاملاً بلا أي فجوة مرجعية**. | برهان ذاتي الاحتواء بالكامل | غير مصوَّغ في CI بعد |


## 10. إضافات الجولة الثامنة عشرة (`2026-12-22T03:52+03:00`)

| الملف / المعرّف | المحتوى | التحقق | حالة Lean/CI |
| --- | --- | --- | :---: |
| `YatesBip3RegRound18.lean` (`L18-01`) | صياغة pure Lean 4.36.0 نقية دون Mathlib لـ `M_1`, `M_2`, `[M_1,M_2]`, `M_1 M_2`, مطابقتَي Cayley–Hamilton، متعددات حدود `a(s,w), b(s,w), c(s,w)`، إلغاء `bCleared(s)=0` ومطابقة `aCleared`/`cCleared` لـ `s=0..4` وحجم بيان الاستعلام `oracleVerts_K33_1_1 = 186`. | Python 3 / SymPy + فحص ساكن نظيف (`23/23` `#print axioms`، `0` كلمات محظورة فعلية) | **`UNCOMPILED`** |


## 11. إضافات الجولة التاسعة عشرة (`2026-12-22T04:26+03:00`)

| الملف / المعرّف | المحتوى | التحقق | حالة Lean/CI |
| --- | --- | --- | :---: |
| `paper_round19_bipartite_3reg_addendum.tex` (`L19-01`) | قسم LaTeX جاهز للدمج في `yates_exact_sharp_sat_paper.tex` يضم المبرهنة التمهيدية `lem:pm-to-matchings-simple-bip` والمبرهنة الكلية `thm:bip3reg-maj-maj-sharpp` (بلا أي فجوة مرجعية أو رسوم متعددة الحواف). | مرتبط بـ `L15-01`–`L15-03` و`L17-01`–`L17-03` و`L18-01` | موثَّق نصياً؛ وحدتا Lean مرفقتان (`UNCOMPILED`) |
| `arXiv cs.CC`/`cs.DS` (`L19-02`) | فحص الموجزين بعد `04:00 +03:00`: لم تصدر دفعة الثلاثاء 22 ديسمبر بعد (`Mon, 21 Dec 2026 05:39Z`). رُصدت 3 أوراق قريبة من المحاور (`2612.26900` حول مركّبات فورييه الصغيرة، `2612.31234` حول إشارة تأثير السبن في Ising، `2612.29936` حول حدود دوائر Nisan–Wigderson الحسابية). | قراءة XML RSS مباشرة | — |


## 12. إضافات الجولة العشرين (`2026-12-22T05:13+03:00`)

| المعرّف | الموضوع | النتيجة الموثَّقة | الأثر على الورقة |
| --- | --- | --- | :---: |
| `L20-01` | **فرز الأوراق الثلاث المرصودة من `arXiv` (`2612.26900`, `2612.31234`, `2612.29936`)** | فُحصت الملخصات مباشرة عبر `export.arxiv.org`: (1) `2612.26900` حدود دنيا لدوائر الدوران المستوية المتعامدة لتحويل Walsh–Hadamard؛ (2) `2612.31234` اكتمال `Promise-PostBPP` لتحديد إشارة تأثير السبن في نموذج Ising محدود الدرجة عند $\beta=1$؛ (3) `2612.29936` حدود دنيا $q^{(\alpha-o(1))\sqrt{d}}$ لدوائر الحساب العامة لمتعددة حدود Nisan–Wigderson. | **لا تأثير** على حدود Yates أو مبرهنة اكتمال `#P` (`L17-03`)؛ يُذكر `2612.31234` فقط كمرجع سياقي لإشارات الارتباط الحراري. |


## 13. إضافات الجولة الحادية والعشرين (`2026-12-22T06:08+03:00`)

| المعرّف | الاسم والتوقيع الرياضي | التحقق | الأثر |
| --- | --- | --- | :---: |
| `L21-01` | **برهان تحليلي سطري لإيجابية $t'(s) > 0$ لجميع $s \ge 0$:** $t'(s) = \dfrac{8(21(s+17)^2 + 5609)}{(21s^2 + 718s + 528)^2} > 0$ (البسط $168s^2 + 5712s + 93424$ بمميّز $\Delta = -30{,}153{,}984 < 0$، والمقام موجب لجميع $s \ge 0$). | Python 3 / SymPy | يسدّ آخر خطوة غير صريحة في `lem:pm-to-matchings-simple-bip` (`paper_round19_bipartite_3reg_addendum.tex`) |


## 14. إضافات الجولة الثانية والعشرين (`2026-12-22T07:10+03:00`)

| المعرّف | الإجراء / التحقق | النتيجة | حالة Lean/CI |
| --- | --- | --- | :---: |
| `L22-01` | **جرد شامل وإغلاق فجوة `#print axioms` في 3 وحدات Lean محلية** | وُجدت `23` `#print axioms` ناقصة (`YatesK33Mod5Round16`: `6`، `YatesK4Mod5Round15`: `7`، `YatesMAJ4Round8`: `10`) وأُضيفت جميعها بالكامل؛ أصبح إجمالي الحزمة **`10` ملفات / `347` مبرهنة / `347/347` `#print axioms` / `0` كلمات محظورة**. | جاهز للرفع إلى CI (`UNCOMPILED` للوحدات المحلية) |
| `L22-02` | **دمج برهان `L21-01` في ملحق الورقة** | حُدّث `paper_round19_bipartite_3reg_addendum.tex` بإدراج الصيغة التحليلية $t'(s)=\frac{8(21(s+17)^2+5609)}{(21s^2+718s+528)^2}>0$ مباشرةً داخل برهان `lem:pm-to-matchings-simple-bip`. | موثَّق نصياً |


## الجولة 30 — تدقيق CI المباشر ومسح `ECCC` / `LIPIcs` (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **حالة GitHub CI الحية (`Musab-Banat/p-vs-np-yates-lean4`):** التشغيل **`#4`** (`completed`, `success`) على `main` (`f4430a6d30`, `2026-12-21T15:49:55Z`). الملفات المرفوعة على `main/lean/`: `Phase2_TMRunner.lean`, `PvsNPPhase1.lean`, `YatesBoundsRound7.lean`, `YatesExactSharpSAT.lean`, `YatesMAJ4Round8.lean`, `YatesSpaceFMMRound9.lean` (مقارنة الأحجام محليًا مقابل `main`: `YatesSpaceFMMRound9.lean`: `13,778` مقابل `13,784` بايت (`-6`)؛ `YatesMAJ4Round8.lean`: `+388` بايت بسبب أسطر `#print axioms` المضافة؛ `YatesExactSharpSAT.lean`: `+138` بايت؛ `YatesBoundsRound7.lean`: `+2` بايت). لم تُولَّد ملفات `UNCOMPILED` جديدة التزاماً بأولوية تصفير التراكم المحلي.
- **أهم مراجع `ECCC` و`LIPIcs` 2026 المقارَنة بورقة `yates_exact_sharp_sat_paper.tex`:**
  1. **Lijie Chen, Avishay Tal, Yichuan Wang (`STOC 2026 / ECCC TR26-039`, مارس 2026):** خوارزمية `CAPP` حتمية بزمن $2^n/n^{\omega(1)}$ لدوائر $\oplus_2 \circ \mathrm{THR} \circ \mathrm{THR}$ و$\oplus_2 \circ \mathrm{SYM} \circ \mathrm{THR}$ بحجم $O(n^{2.5-\varepsilon})$ (قراءة غير محدودة، تقريب بخطأ مضاف $\delta$). المقارنة: نتيجتنا تعطي عدّاً دقيقاً `#SAT` بلا خطأ لفئة `SYM_k ∘ THR_m` محدودة القراءة.
  2. **Christian Reitwießner (`ECCC TR26-330`, نوفمبر 2026):** حدّ أعلى لحجم دوائر `THR ∘ THR` لحساب دالة Andreev يبلغ $(5/16 + o(1))n^2$ بوابة (أوزان صغيرة تعطي أيضاً `THR ∘ MAJ`).
  3. **Byramji, Dahiya, Lovett (`ECCC TR26-369`, ديسمبر 2026):** حدّ ارتباط مُحكم لدالة الأغلبية مع كثيرات الحدود منخفضة الدرجة على $\mathbb{F}_2$ (حلّ حدسية Viola من ICALP 2021).
  4. **Arenas, Broadrick, Liew, Van den Broeck (`arXiv:2612.32138`, 2026):** `d-DNNF` غير مغلقة كثيرياً تحت النفي ($O(n)$ مقابل $2^{\Omega(n)}$ حتى لـ DNNF عامة)، ما يستبعد اختزالات النفي الساذجة للعدّ الدقيق.
  5. **Jain et al. (`LIPIcs SAT 2026.20`, يوليو 2026):** خوارزميات جديدة لـ `Parity-SAT` والنسخ محدودة التكرار.
  6. **Cai & Young (`LIPIcs ITCS 2026.32`, يناير 2026):** نتائج تقارب مدار الإغلاق ومعكوس مبرهنة `Holant`.
- **حالة التحقق من `arXiv:2612.34699` (دحض `#ETH`) و`arXiv:2612.35411`:** قيد الانتظار — لم تتوفر مقتطفات PDF مفهرسة أو تأكيد ثانوي عبر البحث هذا التشغيل، لذا لا يُعتمد أي ادعاء منهما في الورقة قبل قراءة النص الكامل وتدقيقه مستقلاً.


## الجولة 31 — مزامنة `YatesSpaceFMMRound9.lean` ورقعة الأعمال ذات الصلة (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **حالة GitHub CI الحية (`Musab-Banat/p-vs-np-yates-lean4`):** التشغيل **`#4`** (`success` على `main` عند الالتزام `f4430a6d30`).
- **مزامنة محلية:** طُبِّق تصحيح `def -> abbrev` على `ratLt` و`ratLe` في `YatesSpaceFMMRound9.lean` محليًا فأصبح مطابقًا بايت-ببايت لنسخة `main` (`13,784` بايت، `match=True`). لم تُولَّد ملفات Lean `UNCOMPILED` جديدة.
- **ملف جديد للورقة:** أُنشئ `paper_round31_related_work_patch.tex` لدمج مقارنة المراجع الستة المتحقَّق منها لعام 2026 (`Chen–Tal–Wang TR26-039 (STOC 2026)`, `Reitwießner TR26-330`, `Byramji–Dahiya–Lovett TR26-369`, `Arenas et al. 2612.32138`, `Jain et al. SAT 2026.20`, `Cai & Young ITCS 2026.32`) في `yates_exact_sharp_sat_paper.tex` مع استبعاد المراجع غير المتحقَّق منها (`2612.34699`, `2612.35411`).


## الجولة 32 — فحص CI الحي ومعايرة حدود DP لعائلة `K_m` (قراءة `r=2` وتداخل `1`) (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **حالة CI الحية (`Musab-Banat/p-vs-np-yates-lean4`):** تقدّم إلى التشغيل الأخضر **`#5`** (`completed | success` على `main` عند **`8065fee3ba`**، `2026-12-22T13:41:41Z`)! لم تُولَّد ملفات Lean `UNCOMPILED` جديدة.
- **تحقّق Python (`MAJ ∘ MAJ` بقراءة `r=2` وتداخل زوجي `≤ 1` على الرسم التام `K_m`):**
  - `K_3` (`n=3`, `t=1`, `top=2`): `#SAT = 7 / 8` (`p = 0.875000`) | ذروة DP = `5` حالة مقابل `2^3 = 8`.
  - `K_4` (`n=6`, `t=2`, `top=3`): `#SAT = 26 / 64` (`p = 0.406250`) | ذروة DP = `39` حالة مقابل `2^6 = 64`.
  - `K_5` (`n=10`, `t=2`, `top=3`): `#SAT = 793 / 1024` (`p = 0.774414`) | ذروة DP = `162` حالة مقابل `2^{10} = 1024`.
- **الاستخلاص الهيكلي (عائق مرفوض موثَّق):** تقليم الحالة عند العتبة `t` يضمن مطابقة تامة لـ `#SAT` (بخطأ صفر) ويقلّص الجدول مقارنةً بـ `2^n` عند `n = C(m,2)`، لكن الفضاء الأسوأ ينمو بـ `(t+1)^m = 2^{O(√n log n)}` (شبه أسّي في `n`، وليس كثير حدود) — لذا لا يكفي تقليم الدرجة الساذج لإغلاق فجوة `CAPP` الحتمية بزمن كثير الحدود عند `r=2` وتداخل `1`.


## الجولة 33 — توزيع `#SAT` الدقيق لـ `K_{3,3}` و`K_{3,4}` (`YatesK33MajMajRound33.lean`) (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **حالة CI المرجعية (`Musab-Banat/p-vs-np-yates-lean4`):** التشغيل **`#5`** (`success`، `8065fee3ba`).
- **ملف Lean جديد (`UNCOMPILED`):** `YatesK33MajMajRound33.lean` (`0 imports`, `0 sorry`, `0 omega`, `19` مبرهنة مع `#print axioms` كامل، بانتظار الرفع إلى CI):
  - `K_{3,3}` (`n=9`، `t=2`): `[34, 60, 126, 72, 126, 60, 34]` (متناظر ذاتيًا)، `#SAT(≥ 4) = 220/512`، انحياز الزوجية `320 - 192 = 128 = 2^7`، ذروة DP = `222 < 512`.
  - `K_{3,4}` (`n=12`، `t_L=t_R=2`): `[73, 217, 534, 576, 978, 810, 691, 217]`، `#SAT(≥ 4) = 2696/4096`، الزوجي = `2276`، الفردي = `1820`، ذروة DP = `787 < 4096`.


## تحديث التدقيق النقدي (Red-Team) — مزامنة `Actions #5` و`ω < 2.371339` (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **مزامنة CI:** **`Actions #5`** (`completed | success` على `main`، الالتزام `8065fee3ba`، `2026-12-22T13:41:41Z` — الجولات 10–18 + `axiom audits`، `12/12` ملفًا أخضر).
- **التحقق من البديهيات المحظورة:** `0` إصابات برمجية فعلية لـ `sorryAx` أو `native_decide` أو `_native.` أو `ofReduceBool` أو `trustCompiler` عبر ملفات الجولات 9–18 (`242` إعلان `#print axioms`). **ملاحظة شفافة:** واجهة GitHub العامة لا تعرض مخرج stdout الخام من سجل `Actions #5` دون رمز مصادقة، لذا يُسجَّل هنا الجرد الكامل لإعلانات `#print axioms` المصرح بها في الكود المصدري إلى حين لصق مخرج السجل الخام.
- **تأكيد `YatesSpaceFMMRound9.lean`:** يحتوي على `abbrev ratLt` و`abbrev ratLe` (مطابق بايت-ببايت لـ `main`، `13,784` بايت).
- **تحديث أسّ ضرب المصفوفات (`ω < 2.371339`، Alman et al., SODA 2025 بدل `2.371552`):**
  - `Δω = -0.000213`.
  - `ω/3`: `0.790517` -> **`0.790446`** | `ω/2`: `1.185776` -> **`1.185669`**.
  - عتبة المقارنة `1 - (3 - ω)/r`:
    - `r=2`: `0.685776` -> **`0.685669`**
    - `r=3`: `0.790517` -> **`0.790446`**
    - `r=4`: `0.842888` -> **`0.842835`**
    - `r=5`: `0.874310` -> **`0.874268`**
- **العوائق المرفوضة (كي لا تُكرَّر):**
  - `def ratLt/ratLe` بدل `abbrev`: **مرفوض** — يفشل توليف `Decidable` في Lean `4.36.0` (أُصلح في الالتزام `45087577dd`).
  - تطبيق `omega` على تعريفات معتمة في `YatesBoundsRound7.lean`: **مرفوض** — لا يفكّك `def` غير الاختزالية (أُصلح بـ `rfl` في الالتزام `e36a3fb00c`).
  - اعتماد ادعاءات `ω ≤ 9/4` غير المحكَّمة (أكتوبر 2026): **مرفوض** — يُعتمد فقط الحدّ المحكَّم `ω < 2.371339` (Alman et al., SODA 2025).

### جرد إعلانات `#print axioms` الكامل للجولات 9–18 (`242` إعلانًا)
- **`YatesSpaceFMMRound9.lean`** (67 إعلان):
  - `#print axioms YatesSpaceFMMRound9.p2_10_eq`
  - `#print axioms YatesSpaceFMMRound9.p3_5_eq`
  - `#print axioms YatesSpaceFMMRound9.p3_10_eq`
  - `#print axioms YatesSpaceFMMRound9.log2_3_gt_1_pow`
  - `#print axioms YatesSpaceFMMRound9.log2_3_lt_2_pow`
  - `#print axioms YatesSpaceFMMRound9.log2_3_gt_3_2_pow`
  - `#print axioms YatesSpaceFMMRound9.log2_3_lt_8_5_pow`
  - `#print axioms YatesSpaceFMMRound9.log2_3_gt_19_12_pow`
  - `#print axioms YatesSpaceFMMRound9.log2_3_lt_65_41_pow`
  - `#print axioms YatesSpaceFMMRound9.log2_3_gt_84_53_pow`
  - `#print axioms YatesSpaceFMMRound9.log2_3_chain_3_2_lt_19_12`
  - `#print axioms YatesSpaceFMMRound9.log2_3_chain_19_12_lt_84_53`
  - `#print axioms YatesSpaceFMMRound9.log2_3_chain_84_53_lt_65_41`
  - `#print axioms YatesSpaceFMMRound9.log2_3_chain_65_41_lt_8_5`
  - `#print axioms YatesSpaceFMMRound9.log2_3_chain_8_5_lt_2_1`
  - `#print axioms YatesSpaceFMMRound9.delta_m3_lo_chain_1`
  - `#print axioms YatesSpaceFMMRound9.delta_m3_lo_chain_2`
  - `#print axioms YatesSpaceFMMRound9.delta_m3_mid_gap`
  - `#print axioms YatesSpaceFMMRound9.delta_m3_hi_chain`
  - `#print axioms YatesSpaceFMMRound9.delta_m4_lo_chain_1`
  - `#print axioms YatesSpaceFMMRound9.delta_m4_lo_chain_2`
  - `#print axioms YatesSpaceFMMRound9.delta_m4_mid_gap`
  - `#print axioms YatesSpaceFMMRound9.delta_m4_hi_chain`
  - `#print axioms YatesSpaceFMMRound9.delta_m3_lt_delta_m4_strict`
  - `#print axioms YatesSpaceFMMRound9.div9_lt_div6_param`
  - `#print axioms YatesSpaceFMMRound9.fmm_ideal_beats_m4_upper`
  - `#print axioms YatesSpaceFMMRound9.m4_exp_bracket_ordered`
  - `#print axioms YatesSpaceFMMRound9.m4_upper_beats_fmm_cur`
  - `#print axioms YatesSpaceFMMRound9.fmm_cur_beats_m3_upper`
  - `#print axioms YatesSpaceFMMRound9.m3_exp_bracket_ordered`
  - `#print axioms YatesSpaceFMMRound9.m3_upper_lt_brute_force`
  - `#print axioms YatesSpaceFMMRound9.omega_star_m4_gt_2`
  - `#print axioms YatesSpaceFMMRound9.omega_star_m4_ordered`
  - `#print axioms YatesSpaceFMMRound9.omega_star_m4_lt_cur`
  - `#print axioms YatesSpaceFMMRound9.omega_star_m3_gt_cur`
  - `#print axioms YatesSpaceFMMRound9.omega_star_m3_ordered`
  - `#print axioms YatesSpaceFMMRound9.omega_star_m3_lt_3`
  - `#print axioms YatesSpaceFMMRound9.st_exp_m3_num12`
  - `#print axioms YatesSpaceFMMRound9.st_exp_m4_num12`
  - `#print axioms YatesSpaceFMMRound9.st_exp_poly_num12`
  - `#print axioms YatesSpaceFMMRound9.st_exp_order_poly_lt_m3_lt_m4`
  - `#print axioms YatesSpaceFMMRound9.st_time_saving_m4_gt_m3`
  - `#print axioms YatesSpaceFMMRound9.st_product_m3_lt_m4`
  - `#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n12`
  - `#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n24`
  - `#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n48`
  - `#print axioms YatesSpaceFMMRound9.m4_st_exp_lt_poly_n72`
  - `#print axioms YatesSpaceFMMRound9.m4_st_exp_gt_poly_n76`
  - `#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n12`
  - `#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n36`
  - `#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n72`
  - `#print axioms YatesSpaceFMMRound9.m3_st_exp_lt_poly_n120`
  - `#print axioms YatesSpaceFMMRound9.m3_st_exp_gt_poly_n126`
  - `#print axioms YatesSpaceFMMRound9.time_m4_lt_m3_n12`
  - `#print axioms YatesSpaceFMMRound9.space_m3_lt_m4_n12`
  - `#print axioms YatesSpaceFMMRound9.seed_exponent_add_param`
  - `#print axioms YatesSpaceFMMRound9.seed_caseA_tie_k16`
  - `#print axioms YatesSpaceFMMRound9.seed_caseA_win_k17`
  - `#print axioms YatesSpaceFMMRound9.seed_caseA_win_k20`
  - `#print axioms YatesSpaceFMMRound9.seed_caseB_fail_k29`
  - `#print axioms YatesSpaceFMMRound9.seed_caseB_win_k30`
  - `#print axioms YatesSpaceFMMRound9.seed_caseB_win_k32`
  - `#print axioms YatesSpaceFMMRound9.seed_caseC_fail_k11`
  - `#print axioms YatesSpaceFMMRound9.seed_caseC_win_k12`
  - `#print axioms YatesSpaceFMMRound9.seed_caseC_win_k16`
  - `#print axioms YatesSpaceFMMRound9.cond_exp_overhead_win_k20`
  - `#print axioms YatesSpaceFMMRound9.cond_exp_seed_budget_param`
- **`YatesMAJ5Round10.lean`** (72 إعلان):
  - `#print axioms YatesMAJ5Round10.inputs5_length`
  - `#print axioms YatesMAJ5Round10.maj5_sum_eq`
  - `#print axioms YatesMAJ5Round10.maj5_sumSq_eq`
  - `#print axioms YatesMAJ5Round10.maj5_c1Num_eq`
  - `#print axioms YatesMAJ5Round10.maj5_c2Num_eq`
  - `#print axioms YatesMAJ5Round10.maj5_c3Num_eq`
  - `#print axioms YatesMAJ5Round10.maj5_c4Num_eq`
  - `#print axioms YatesMAJ5Round10.maj5_c5Num_eq`
  - `#print axioms YatesMAJ5Round10.maj5_c1_reduced`
  - `#print axioms YatesMAJ5Round10.maj5_c3_reduced_abs`
  - `#print axioms YatesMAJ5Round10.maj5_c5_reduced`
  - `#print axioms YatesMAJ5Round10.maj5_w1_num64`
  - `#print axioms YatesMAJ5Round10.maj5_w3_num64`
  - `#print axioms YatesMAJ5Round10.maj5_w5_num64`
  - `#print axioms YatesMAJ5Round10.maj5_w3_reduced`
  - `#print axioms YatesMAJ5Round10.maj5_parseval_64`
  - `#print axioms YatesMAJ5Round10.maj5_parseval_eq_one`
  - `#print axioms YatesMAJ5Round10.maj5_parseval_1024`
  - `#print axioms YatesMAJ5Round10.maj5_cov_pos_64`
  - `#print axioms YatesMAJ5Round10.maj5_cov_neg_64`
  - `#print axioms YatesMAJ5Round10.maj5_cov_eq_c1_sq`
  - `#print axioms YatesMAJ5Round10.maj5_total_inf_num64`
  - `#print axioms YatesMAJ5Round10.maj5_total_inf_reduced`
  - `#print axioms YatesMAJ5Round10.maj5_5reg_lower_num`
  - `#print axioms YatesMAJ5Round10.maj5_5reg_upper_num`
  - `#print axioms YatesMAJ5Round10.maj5_5reg_bounds_ordered`
  - `#print axioms YatesMAJ5Round10.maj5_5reg_universal_bounds`
  - `#print axioms YatesMAJ5Round10.k6_maj5_all_plus`
  - `#print axioms YatesMAJ5Round10.k6_maj5_all_minus`
  - `#print axioms YatesMAJ5Round10.k6_maj5_min_reduced`
  - `#print axioms YatesMAJ5Round10.k6_maj5_max_reduced`
  - `#print axioms YatesMAJ5Round10.k6_maj5_bounds_ordered`
  - `#print axioms YatesMAJ5Round10.k6_maj5_in_bounds`
  - `#print axioms YatesMAJ5Round10.inputs6_length`
  - `#print axioms YatesMAJ5Round10.k4_plus_s1_eq`
  - `#print axioms YatesMAJ5Round10.k4_plus_s2_eq`
  - `#print axioms YatesMAJ5Round10.k4_plus_s4_eq`
  - `#print axioms YatesMAJ5Round10.k4_minus_s1_eq`
  - `#print axioms YatesMAJ5Round10.k4_minus_s2_eq`
  - `#print axioms YatesMAJ5Round10.k4_minus_s4_eq`
  - `#print axioms YatesMAJ5Round10.k4_plus_var16_eq`
  - `#print axioms YatesMAJ5Round10.k4_plus_var_reduced`
  - `#print axioms YatesMAJ5Round10.k4_plus_m4_128_eq`
  - `#print axioms YatesMAJ5Round10.k4_plus_m4_reduced`
  - `#print axioms YatesMAJ5Round10.k4_plus_kappa4_256`
  - `#print axioms YatesMAJ5Round10.k4_minus_var16_eq`
  - `#print axioms YatesMAJ5Round10.k4_minus_var_reduced`
  - `#print axioms YatesMAJ5Round10.k4_minus_m4_128_eq`
  - `#print axioms YatesMAJ5Round10.k4_minus_m4_reduced`
  - `#print axioms YatesMAJ5Round10.k4_minus_kappa4_256`
  - `#print axioms YatesMAJ5Round10.evenParity3_len`
  - `#print axioms YatesMAJ5Round10.oddParity3_len`
  - `#print axioms YatesMAJ5Round10.evenParity3_e1_a`
  - `#print axioms YatesMAJ5Round10.evenParity3_e1_b`
  - `#print axioms YatesMAJ5Round10.evenParity3_e1_c`
  - `#print axioms YatesMAJ5Round10.evenParity3_e2_ab`
  - `#print axioms YatesMAJ5Round10.evenParity3_e2_ac`
  - `#print axioms YatesMAJ5Round10.evenParity3_e2_bc`
  - `#print axioms YatesMAJ5Round10.oddParity3_e1_a`
  - `#print axioms YatesMAJ5Round10.oddParity3_e1_b`
  - `#print axioms YatesMAJ5Round10.oddParity3_e1_c`
  - `#print axioms YatesMAJ5Round10.oddParity3_e2_ab`
  - `#print axioms YatesMAJ5Round10.oddParity3_e2_ac`
  - `#print axioms YatesMAJ5Round10.oddParity3_e2_bc`
  - `#print axioms YatesMAJ5Round10.maj3_uniform_count_eq`
  - `#print axioms YatesMAJ5Round10.maj3_odd_count_eq`
  - `#print axioms YatesMAJ5Round10.maj3_even_count_eq`
  - `#print axioms YatesMAJ5Round10.maj3_uniform_prob_half`
  - `#print axioms YatesMAJ5Round10.maj3_odd_gt_half`
  - `#print axioms YatesMAJ5Round10.maj3_even_lt_half`
  - `#print axioms YatesMAJ5Round10.maj3_odd_bias_pos`
  - `#print axioms YatesMAJ5Round10.maj3_even_bias_neg`
- **`YatesMcDiarmidRound11.lean`** (50 إعلان):
  - `#print axioms YatesMcDiarmidRound11.regularity_sq_identity`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_num_factor`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_den_factor`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_exponent_cross`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_exponent_div`
  - `#print axioms YatesMcDiarmidRound11.reg_m3_k4_n6`
  - `#print axioms YatesMcDiarmidRound11.reg_sq_m3_k4_n6`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_cross_m3_k4`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_div_m3_k4`
  - `#print axioms YatesMcDiarmidRound11.reg_m4_k4_n8`
  - `#print axioms YatesMcDiarmidRound11.reg_sq_m4_k4_n8`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_cross_m4_k4`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_div_m4_k4`
  - `#print axioms YatesMcDiarmidRound11.reg_m5_k4_n10`
  - `#print axioms YatesMcDiarmidRound11.reg_sq_m5_k4_n10`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_cross_m5_k4`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_div_m5_k4`
  - `#print axioms YatesMcDiarmidRound11.reg_sq_m3_k2_n3`
  - `#print axioms YatesMcDiarmidRound11.reg_sq_m4_k2_n4`
  - `#print axioms YatesMcDiarmidRound11.reg_sq_m5_k2_n5`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_m3_eq_m4_k4`
  - `#print axioms YatesMcDiarmidRound11.mcdiarmid_m4_eq_m5_k4`
  - `#print axioms YatesMcDiarmidRound11.internal_sum_eq_3`
  - `#print axioms YatesMcDiarmidRound11.cross_sum_eq_6`
  - `#print axioms YatesMcDiarmidRound11.incident_sum_eq_5`
  - `#print axioms YatesMcDiarmidRound11.total_sum_eq_9`
  - `#print axioms YatesMcDiarmidRound11.internal_rat_eq_1_3`
  - `#print axioms YatesMcDiarmidRound11.cross_rat_eq_2_3`
  - `#print axioms YatesMcDiarmidRound11.total_rat_eq_1`
  - `#print axioms YatesMcDiarmidRound11.incident_double_count`
  - `#print axioms YatesMcDiarmidRound11.two_omega_lt_five_scaled`
  - `#print axioms YatesMcDiarmidRound11.two_omega_margin_scaled`
  - `#print axioms YatesMcDiarmidRound11.two_omega_div9_lt_5_9`
  - `#print axioms YatesMcDiarmidRound11.two_w_lt_five_of_le`
  - `#print axioms YatesMcDiarmidRound11.mem_gap_hi_eq_4`
  - `#print axioms YatesMcDiarmidRound11.mem_gap_rat_eq_4_9`
  - `#print axioms YatesMcDiarmidRound11.mem_gap_lt_4_9`
  - `#print axioms YatesMcDiarmidRound11.mem_gap_diff_num`
  - `#print axioms YatesMcDiarmidRound11.mem_gap_diff_eq_1_3`
  - `#print axioms YatesMcDiarmidRound11.k222_gt_5_9_cleared`
  - `#print axioms YatesMcDiarmidRound11.k222_gt_5_9`
  - `#print axioms YatesMcDiarmidRound11.k222_margin`
  - `#print axioms YatesMcDiarmidRound11.k44_gt_5_9_cleared`
  - `#print axioms YatesMcDiarmidRound11.k44_gt_5_9`
  - `#print axioms YatesMcDiarmidRound11.k44_margin`
  - `#print axioms YatesMcDiarmidRound11.k55_gt_5_9_cleared`
  - `#print axioms YatesMcDiarmidRound11.k55_gt_5_9`
  - `#print axioms YatesMcDiarmidRound11.k55_margin`
  - `#print axioms YatesMcDiarmidRound11.counterexample_k222_lt_k44`
  - `#print axioms YatesMcDiarmidRound11.counterexample_k44_lt_k55`
- **`YatesK4Mod5Round15.lean`** (12 إعلان):
  - `#print axioms pK4_mod5_eq_target`
  - `#print axioms choose_upper_zero`
  - `#print axioms choose_diag_one`
  - `#print axioms C4_mod5_matches_choose`
  - `#print axioms det_unit_lt_mod5`
  - `#print axioms pK4_palindromic`
  - `#print axioms pK4_sum_eq_64`
  - `#print axioms pK4_matchings_eq_10`
  - `#print axioms choose_diag_mod5_one`
  - `#print axioms det_k1_mod5`
  - `#print axioms det_k2_mod5`
  - `#print axioms det_k3_mod5`
- **`YatesK33Mod5Round16.lean`** (18 إعلان):
  - `#print axioms pK33_sum_eq_512`
  - `#print axioms pK33_palindromic`
  - `#print axioms pK33_matchings_eq_34`
  - `#print axioms fK33_eq_half_pK33`
  - `#print axioms fK33_mod5_eq_target`
  - `#print axioms diagMod5_nonzero`
  - `#print axioms mul_nonzero_mod5`
  - `#print axioms detGMod5_nonzero`
  - `#print axioms pow2Mod5_nonzero`
  - `#print axioms detCHatMod5_nonzero`
  - `#print axioms detCHatMod5_k1`
  - `#print axioms detCHatMod5_k8`
  - `#print axioms detCHatMod5_k2`
  - `#print axioms detCHatMod5_k3`
  - `#print axioms detCHatMod5_k4`
  - `#print axioms detCHatMod5_k5`
  - `#print axioms detCHatMod5_k6`
  - `#print axioms detCHatMod5_k7`
- **`YatesBip3RegRound18.lean`** (23 إعلان):
  - `#print axioms M1_symm`
  - `#print axioms M2_symm`
  - `#print axioms M1_det`
  - `#print axioms M1_tr`
  - `#print axioms M2_det`
  - `#print axioms M2_tr`
  - `#print axioms M1_M2_product`
  - `#print axioms M1_M2_commutator`
  - `#print axioms M1_cayley_hamilton`
  - `#print axioms M2_cayley_hamilton`
  - `#print axioms bCleared_s0`
  - `#print axioms bCleared_s1`
  - `#print axioms bCleared_s2`
  - `#print axioms bCleared_s3`
  - `#print axioms bCleared_s4`
  - `#print axioms aCleared_eq_diag_s0`
  - `#print axioms aCleared_eq_diag_s1`
  - `#print axioms aCleared_eq_diag_s2`
  - `#print axioms cCleared_eq_diag_s0`
  - `#print axioms cCleared_eq_diag_s1`
  - `#print axioms cCleared_eq_diag_s2`
  - `#print axioms Msw_match_1_2`
  - `#print axioms oracleVerts_K33_1_1`


## الجولة 34 — تحديث `ω < 2.371339` داخل ملفَي Lean وإعداد حزمة `CI #6` (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **حالة CI الحية:** لا يزال آخر تشغيل أخضر **`#5`** (`success`، `8065fee3ba`).
- **تحديث `2371552 -> 2371339` (Alman et al., SODA 2025):**
  - `YatesSpaceFMMRound9.lean` (مع الإبقاء على `abbrev ratLt` و`abbrev ratLe`) — جميع المتراجحات الأربع (`53/72 < ω/3 < 304/369` و`53/24 < ω < 304/123`) مؤكَّدة بـ `Fraction` في Python (`True`).
  - `YatesMcDiarmidRound11.lean` — استبدال جميع مواضع `2371552` / `2.371552`.
- **حزمة الرفع الجاهزة لـ `CI #6`:** `p_vs_np_round34_ci6_ready.zip` (تضم `lean/YatesK33MajMajRound33.lean` + `lean/YatesSpaceFMMRound9.lean` + `lean/YatesMcDiarmidRound11.lean` + `README.md` + `LEMMAS_VERIFIED.md`). الملفات الثلاثة المعدَّلة/الجديدة **`UNCOMPILED`** محليًا حتى تشغيل `CI #6`.


## الجولة 35 — بوابة الفحص الساكن الإلزامي قبل الرفع (`Layer-1`) و`MANIFEST.sha256` (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **حالة CI الحية (`Musab-Banat/p-vs-np-yates-lean4`):** لا يزال آخر تشغيل أخضر **`#5`** (`success`، `8065fee3ba`).
- **نتيجة البوابة الساكنة (تجريد تعليقات `--` و`/- ... -/` + قائمة الحظر الكاملة + `100% #print axioms` + أفخاخ Lean `4.36.0`):** **`PASS`** على ملفات حزمة `CI #6` الثلاثة (`YatesK33MajMajRound33.lean`، `YatesSpaceFMMRound9.lean`، `YatesMcDiarmidRound11.lean`) — `0` رموز محظورة، `0` `def ratLt/ratLe`، `0` `#print axioms` مفقودة، و`MANIFEST.sha256` مولَّد محليًا. تبقى الملفات الثلاثة **`UNCOMPILED`** حتى دفع `p_vs_np_round34_ci6_ready.zip` ونجاح `CI #6`.


## الجولة 36 — `#SAT` الدقيق على بيان بيترسن (`V=10, E=15, girth=5`, قراءة `2`, تداخل `≤1`) (2026-12-22)

- **التصريح الصريح:** لم أثبت المسألة.
- **حالة CI الحية (`Musab-Banat/p-vs-np-yates-lean4`):** **`CI #6` (`completed | success`، `b5fea41098`)**.
- **الملف الجديد (`UNCOMPILED`، `Layer-1 PASS`):** `YatesPetersenMajMajRound36.lean` (`18` مبرهنة، `18/18` `#print axioms`، `0 omega`، `0` رموز محظورة، `sha256=b5d7f27f80d7`).
- **مدرج `#SAT` الدقيق لـ `SYM_10 ∘ MAJ_3` على بيان بيترسن (`2^15 = 32,768` إسنادًا):**
  - `[332, 1200, 2460, 4160, 5400, 5664, 5400, 4160, 2460, 1200, 332]`
  - `AND_10 ∘ MAJ_3 = 332` | `MAJ_10(≥6) ∘ MAJ_3 = 13,552` (`0.413574`) | `MAJ_10(≥5) ∘ MAJ_3 = 19,216` (`0.586426`) | `PARITY_10 ∘ MAJ_3 = 16,384` (توازن دقيق `1/2`).
  - تماثل الذات الثنائي `h_k = h_{10-k}` مُتحقَّق منه بالكامل حسابيًا وبصيغة `rfl` في Lean.
