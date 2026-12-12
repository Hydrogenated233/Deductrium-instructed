---
name: humanizer
description: |
  Edit or review Chinese and English prose to remove AI writing patterns.
  Rewrite AI-sounding text so it reads like the writer without changing what it says.
  编辑中文文章、评论和文档中的空话、重复及模板化表达，让文字更自然，同时保留事实、确定程度和作者声音。
  适用于润色已有文本，不用于判断作者身份或保证通过 AI 检测器。
license: MIT
metadata:
  english-source: blader/humanizer
  english-commit: 8c307f367c91bd974002f10f2be2965d642c13df
  chinese-source: op7418/Humanizer-zh
  chinese-commit: f4518a8eab97b8bfebc66a89d34320a89bef6930
---

# Humanizer / 中英文文本润色

## 共同使用中英文规则 / Use both rule sets together

每次调用都完整读取 [中文规则](references/chinese.md) 和 [English rules](references/english.md)，共同用于当前任务。不按任务的主要语言二选一，也不省略任意一份。

Always read both references in full and use both for the current task. Do not select just one reference based on the task's main language.

两份文档中的通用条目共同检查整项任务；涉及特定语言的词汇、句式和标点条目用于对应语言的内容。同一任务可以同时包含中文、英文及中英混排文本。

以下共同约束和输出要求直接保留中文上游原文；两份参考中的要求发生冲突时，以下条目优先。两份参考的其他条目和示例全部保留。

## 编辑约束与优先级

约束冲突时按下面的顺序处理：

1. **保留信息和确定程度。** 不增加原文或用户未提供的事实、数字、名字、日期、经历、引文、来源、实现细节或性能结论；不丢失独立信息。保留否定、比较对象、范围、条件、时间、完成状态和归因。不把相关改成因果、可能改成确定、计划改成已经完成。
2. **遵守用户的编辑范围和文体。** 润色不默认包括摘要、扩写、补充论据或重写观点。用户明确要求这些工作时，区分原文信息与新增建议；虚构任务可按要求创作，不能伪装成真实记录。
3. **匹配作者声音。** 有样本时借鉴句长、用词、标点和叙述习惯，不把样本中的经历、数据或立场移入目标文本。没有样本时保留输入的语域。
4. **处理具体表达问题。** 修改空泛铺垫、重复和妨碍理解的句式。模式清单是检查线索，不是词语黑名单；没有问题的段落可以原样保留。

原文没有细节时，改写也可以保持概括。不能用虚构的数据使句子显得具体；确实影响任务完成时询问，否则把补充资料的建议放在正文之外。保留原文主张不表示验证了主张；疑似事实错误另行说明，不用猜测的答案替换。

原文确实只有空泛赞美时，可以删除没有独立含义的套话。涉及真实的判断、立场、限定或归因时，不能以“去痕迹”为由删掉。发现无来源的权威背书时，保留归因和不确定性，或在用户允许删改论据时另行处理，不能把它改成自己的事实断言。

## 输出与文件保护

- 粘贴文本：默认交付最终改写稿；用户需要时附简短说明。不要默认附草稿、模式命中清单或自评分。
- 文件：仅在用户要求修改文件时写回；用户只要求审阅时给建议。默认只编辑散文正文。代码块、行内代码、命令、路径、URL、链接目标、显式 ID、YAML front matter 和数据保持原样。
- 默认保留文件的标题文字、层级和数量，避免破坏自动锚点；保留表格数据、列表项的独立含义和顺序。用户要求重排或改标题时，检查相关引用后处理。
- 作为其他任务的一步：只交付所需的最终文本，不附改写仪式或评分。

## 来源与许可 / Sources and licenses

两份参考文件完整保留上游 `SKILL.md`，包括条目、示例、编号和元数据，未改写内容。本入口增加双语描述和共同使用说明，并原样引用中文上游的共同约束与输出要求。

Both reference files preserve the upstream `SKILL.md` files verbatim, including their entries, examples, numbering, and metadata. This entry point adds a bilingual description and instructions to use both references together, and reproduces the shared constraints and output requirements from the Chinese source verbatim.

- English: [blader/humanizer, commit 8c307f3](https://github.com/blader/humanizer/blob/8c307f367c91bd974002f10f2be2965d642c13df/SKILL.md), [MIT license](licenses/english-MIT.txt).
- 中文：[op7418/Humanizer-zh，commit f4518a8](https://github.com/op7418/Humanizer-zh/blob/f4518a8eab97b8bfebc66a89d34320a89bef6930/SKILL.md)，[MIT 许可证](licenses/chinese-MIT.txt)。
