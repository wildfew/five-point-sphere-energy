# 这份研究草稿怎样公开

## 在 GitHub 上发布一个可复核的版本

最接近的同行案例是 Kryvonos、Liehr 和 Taylor 的球面八点能量项目。读者可以从论文中的结论找到 Lean 定理、每组参数的精确证书、独立的 Python 检查和复现说明。你给的交替链案例把中英文 PDF 和 LaTeX 放在首页，标明哪些命题已进 Lean，并邀请读者通过 Issues 勘误。它的 README 列出通讯作者 guowei jiang。在本次核对的仓库根目录里未见 CITATION.cff 或许可证。八维球堆积 Lean 项目则提供数学证明与形式声明的对应表、固定依赖和 CITATION.cff。不同项目选用的材料不同。[八点项目](https://github.com/lukasliehr/Energy-Minimization-8-Points) · [交替链项目](https://github.com/xiujiang4/alternating-particle-chains) · [八维球堆积项目](https://github.com/thefundamentaltheor3m/Sphere-Packing-Lean)

该链模型案例的中英文手稿共用一个三行署名文件。这个文件列出 Codex 和通讯作者 guowei jiang，没有列单位、电子邮箱或 ORCID。本项目首页可通过 GitHub 账号与 Issues 接收反馈，公开草稿前可自行决定署名方式。[案例署名原文件](https://raw.githubusercontent.com/xiujiang4/alternating-particle-chains/main/metadata.tex)

1. 在自己的 GitHub 账号下新建仓库，把项目包**解压后的内容**放到仓库根目录，包括隐藏目录 `.github`。首页会显示 README。保留版本库的 Issues，读者可在那里提供勘误或更早的文献。
2. 首页从手稿链接到代码和验证记录。读者可以先跑 `python code/certificate.py`，再按说明运行 Lean。推送后在 Actions 中确认托管环境的首次检查结果。提交记录保留时间与内容。
3. 为准备引用的那次提交创建标签和 GitHub Release，例如首版可取 `v0.1.0`。引用用该版本页面或固定提交 URL。需要长期保存或 DOI 时，可以连接 Zenodo 再创建用于归档的 release。球面编码研究也有正文引用机构库数据集的先例。[GitHub 归档说明](https://docs.github.com/en/repositories/archiving-a-github-repository/referencing-and-citing-content) · [球面编码论文及其数据集引文](https://arxiv.org/pdf/2403.16874)

公开初稿可以先使用你的账号标识，省略单位、ORCID 和公开邮箱。没有确定署名时保留草稿状态。仓库没有提供再使用授权时，GitHub 的公开、浏览和 fork 规则与再分发许可是不同的事项。希望允许他人复制和改写时，由有权授权的人决定代码与文稿各自适用的条款。正式署名、仓库地址和版本确定后，如希望启用 “Cite this repository”，可在根目录添加 CITATION.cff。[GitHub 引用文件](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/about-citation-files) · [GitHub 许可证说明](https://docs.github.com/en/repositories/managing-your-repositorys-settings-and-features/customizing-your-repository/licensing-a-repository)

## 准备期刊投稿

公开草稿之后仍需选定期刊。以 *Physical Review E* 为例，送同行评审可用 PDF。你需要确定能对推导和文献负责的真人作者、顺序和通讯方式，准备数据可用性声明，并按所投期刊规则披露 AI 实质参与的环节。本项目使用 Codex 检索与比较问题、提出和推演证明、编写与检查代码，以及起草手稿。作者还需亲自核对原猜想语义、既有八点反例、有限证书和全局极限证明。可请球面能量优化领域的研究者优先审读全局下界与相变。APS 要求作者对全文负责，并要求在方法部分披露用于研究的 AI；其网页另有向编辑说明的具体指引。[期刊投稿指南](https://journals.aps.org/pre/authors) · [APS 的 AI 政策](https://journals.aps.org/authors/appropriate-use-ai-tools)

在此次核对的期刊指南中，全文 Lean 化并非送审条件。是否能声称某条定理已经形式化，取决于编译通过的那条定理所量化的对象和假设。稿件的双尺度极限针对全部五点构型。证明一个构型序列的能量极限只给出全局上界，还需要覆盖任意构型的匹配下界。查看仓库的[逐项验证说明](verification/README.md)。

