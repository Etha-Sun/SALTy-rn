import re
def tokens(text):
    return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S))
