import re
KEYWORDS={"if","while","for","return","sizeof","switch","do","else"}
def function_defs(text):
    """{name: (signature+contract text, body text)} of every function *defined* in preprocessed C text."""
    result = {}
    for match in re.finditer(r'(?m)^[A-Za-z_][\w \t\*]*?\b([A-Za-z_]\w*)\s*\(([^;{}]*)\)\s*(?:/\*@(?:(?!\*/).)*\*/)?\s*\{', text, re.S):
        name = match.group(1)
        position = match.end()
        depth = 1
        while depth:
            depth += (text[position] == '{') - (text[position] == '}')
            position += 1
        result[name] = (text[match.start():match.end() - 1], text[match.end():position - 1])
    return result


def callees(body):
    code = re.sub(r'/\*.*?\*/|//[^\n]*', '', body, flags=re.S)
    return {n for n in re.findall(r'\b([A-Za-z_]\w*)\s*\(', code) if n not in KEYWORDS}


def proved_functions(goal_text):
    """Functions with a body that has verification conditions in this goal file (witness names `<fn>_<kind>_wit_<n>`)."""
    return set(re.findall(r'(?m)^Definition (\w+?)_(?:safety|return|entail|partial_solve)_wit_\d+(?:_pure|_aux)? ', goal_text))


def code_tokens(text):
 return re.findall(r'[A-Za-z_]\w*|\d+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S))

