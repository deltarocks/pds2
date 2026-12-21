use crate::lang::Lean;

pub type Tokens = genco::Tokens<Lean>;

const KEYWORDS: &[&str] = &[
	"at", "by", "class", "def", "deriving", "do", "else", "end", "extends", "for", "from", "fun",
	"have", "if", "import", "in", "instance", "let", "match", "namespace", "open", "section",
	"show", "structure", "then", "theorem", "to", "universe", "variable", "where", "with",
];

pub fn ident(name: &str) -> String {
	if KEYWORDS.contains(&name) {
		format!("\u{ab}{name}\u{bb}")
	} else {
		name.to_owned()
	}
}

pub fn text(text: impl Into<String>) -> Tokens {
	let mut out = Tokens::new();
	out.append(genco::tokens::ItemStr::from(text.into()));
	out
}
